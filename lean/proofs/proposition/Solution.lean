import Target

private theorem phase_norm (s : Finset (Fin 2) → ℝ) (σ : Finset (Fin 2)) :
    ‖Complex.exp (-(Complex.ofReal (Real.pi * (σ.card : ℝ) / 2 * s σ)) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem uniform_of_shift
    (phase : Finset (Fin 2) → ℂ) (hphase : ∀ σ, ‖phase σ‖ = 1)
    (lam : ℂ) (v : Finset (Fin 2) → Fin 2 → ℂ) (hv : v ≠ 0)
    (heigen : ∀ τ k,
      phase (symmDiff τ {k}) *
        ((∑ j : Fin 2, v (symmDiff τ {k}) j) - v (symmDiff τ {k}) k) =
        lam * v τ k) :
    ∀ τ₁ τ₂ : Finset (Fin 2),
      (∑ k : Fin 2, ‖v τ₁ k‖ ^ 2) = ∑ k : Fin 2, ‖v τ₂ k‖ ^ 2 := by
  let E : Finset (Fin 2) := ∅
  let A : Finset (Fin 2) := {0}
  let B : Finset (Fin 2) := {1}
  let C : Finset (Fin 2) := {0, 1}
  have hnorm0 (τ : Finset (Fin 2)) :
      ‖lam‖ * ‖v τ 0‖ = ‖v (symmDiff τ {0}) 1‖ := by
    have h := congrArg norm (heigen τ 0)
    simpa [Fin.sum_univ_two, norm_mul, hphase, add_comm, add_left_comm, add_assoc] using h.symm
  have hnorm1 (τ : Finset (Fin 2)) :
      ‖lam‖ * ‖v τ 1‖ = ‖v (symmDiff τ {1}) 0‖ := by
    have h := congrArg norm (heigen τ 1)
    simpa [Fin.sum_univ_two, norm_mul, hphase, add_comm, add_left_comm, add_assoc] using h.symm
  have hflipE0 : symmDiff E {0} = A := by decide
  have hflipE1 : symmDiff E {1} = B := by decide
  have hflipA0 : symmDiff A {0} = E := by decide
  have hflipA1 : symmDiff A {1} = C := by decide
  have hflipB0 : symmDiff B {0} = C := by decide
  have hflipB1 : symmDiff B {1} = E := by decide
  have hflipC0 : symmDiff C {0} = B := by decide
  have hflipC1 : symmDiff C {1} = A := by decide
  have hE0 : ‖lam‖ * ‖v E 0‖ = ‖v A 1‖ := by simpa only [hflipE0] using hnorm0 E
  have hE1 : ‖lam‖ * ‖v E 1‖ = ‖v B 0‖ := by simpa only [hflipE1] using hnorm1 E
  have hA0 : ‖lam‖ * ‖v A 0‖ = ‖v E 1‖ := by simpa only [hflipA0] using hnorm0 A
  have hA1 : ‖lam‖ * ‖v A 1‖ = ‖v C 0‖ := by simpa only [hflipA1] using hnorm1 A
  have hB0 : ‖lam‖ * ‖v B 0‖ = ‖v C 1‖ := by simpa only [hflipB0] using hnorm0 B
  have hB1 : ‖lam‖ * ‖v B 1‖ = ‖v E 0‖ := by simpa only [hflipB1] using hnorm1 B
  have hC0 : ‖lam‖ * ‖v C 0‖ = ‖v B 1‖ := by simpa only [hflipC0] using hnorm0 C
  have hC1 : ‖lam‖ * ‖v C 1‖ = ‖v A 0‖ := by simpa only [hflipC1] using hnorm1 C
  let S : ℝ := ‖v E 0‖ + ‖v E 1‖ + ‖v A 0‖ + ‖v A 1‖ +
    ‖v B 0‖ + ‖v B 1‖ + ‖v C 0‖ + ‖v C 1‖
  have hcases (τ : Finset (Fin 2)) : τ = E ∨ τ = A ∨ τ = B ∨ τ = C := by
    change τ = ∅ ∨ τ = {0} ∨ τ = {1} ∨ τ = {0, 1}
    decide +revert
  have hSpos : 0 < S := by
    have hex : ∃ τ k, v τ k ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      funext τ k
      exact h τ k
    obtain ⟨τ, k, hk⟩ := hex
    rcases hcases τ with h | h | h | h <;> subst τ <;> fin_cases k <;>
      (have hp := norm_pos_iff.mpr hk
       dsimp [S, E, A, B, C] at hp ⊢
       nlinarith [norm_nonneg (v ∅ 0), norm_nonneg (v ∅ 1),
         norm_nonneg (v {0} 0), norm_nonneg (v {0} 1),
         norm_nonneg (v {1} 0), norm_nonneg (v {1} 1),
         norm_nonneg (v {0, 1} 0), norm_nonneg (v {0, 1} 1)])
  have hS : ‖lam‖ * S = S := by
    dsimp [S]
    nlinarith [hE0, hE1, hA0, hA1, hB0, hB1, hC0, hC1]
  have hnorm_lam : ‖lam‖ = 1 := by
    have hp : (‖lam‖ - 1) * S = 0 := by nlinarith [hS]
    rcases mul_eq_zero.mp hp with h | h
    · linarith
    · linarith
  simp only [hnorm_lam, one_mul] at hE0 hE1 hA0 hA1 hB0 hB1 hC0 hC1
  have hweight (τ : Finset (Fin 2)) :
      (∑ k : Fin 2, ‖v τ k‖ ^ 2) = ‖v E 0‖ ^ 2 + ‖v E 1‖ ^ 2 := by
    rcases hcases τ with h | h | h | h <;> subst τ
    · simp [Fin.sum_univ_two]
    · simp only [Fin.sum_univ_two]
      rw [hA0, ← hE0]
      ring
    · simp only [Fin.sum_univ_two]
      rw [← hE1, hB1]
      ring
    · simp only [Fin.sum_univ_two]
      rw [← hA1, ← hB0, ← hE0, ← hE1]
  intro τ₁ τ₂
  rw [hweight τ₁, hweight τ₂]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro s _ lam v hv
  dsimp only
  intro heigen
  apply uniform_of_shift
    (fun σ => Complex.exp (-(Complex.ofReal (Real.pi * (σ.card : ℝ) / 2 * s σ)) * Complex.I))
    (phase_norm s) lam v hv
  intro τ k
  fin_cases k
  · simpa [Fin.sum_univ_two, add_comm, add_left_comm, add_assoc] using heigen τ 0
  · simpa [Fin.sum_univ_two, add_comm, add_left_comm, add_assoc] using heigen τ 1
