import Mathlib

open scoped BigOperators
open Finset

def wishpool_target_prop : Prop :=
  ∀ s : Finset (Fin 2) → ℝ,
    (∀ σ, s σ = -1 ∨ s σ = 1) →
    ∀ (eigenvalue : ℂ) (v : Finset (Fin 2) → Fin 2 → ℂ),
      v ≠ 0 →
      let step : Finset (Fin 2) → Fin 2 → ℂ := fun τ k =>
        let σ := symmDiff τ {k}
        Complex.exp (-(Complex.ofReal (Real.pi * (σ.card : ℝ) / 2 * s σ)) * Complex.I) *
          ((2 / (2 : ℂ)) * (∑ j : Fin 2, v σ j) - v σ k)
      (∀ τ k, step τ k = eigenvalue * v τ k) →
      ∀ τ₁ τ₂ : Finset (Fin 2),
        (∑ k : Fin 2, ‖v τ₁ k‖ ^ 2) = ∑ k : Fin 2, ‖v τ₂ k‖ ^ 2
