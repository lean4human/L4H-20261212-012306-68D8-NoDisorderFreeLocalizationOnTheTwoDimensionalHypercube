# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is disorder-free localization absent from Wang’s two-dimensional hypercube walk?

## Original statement

    Let $I=\{0,1\}$ and let the vertices of the two-dimensional hypercube be the subsets of $I$. For any fixed spin configuration $s$ with $s_\sigma\in\{-1,1\}$ at each vertex $\sigma$, use the Grover coin and the coupling $\phi_\sigma=\pi|\sigma|/2$. Write $v(\sigma,j)\in\mathbb{C}$ for the amplitude at vertex $\sigma$ in coin direction $j\in I$. With $\triangle$ denoting symmetric difference, the reduced evolution in the spin sector $s$ is given by
    
    \[
    (W_s v)(\tau,k)=e^{-i(\pi|\sigma|/2)s_\sigma}
    \left(\frac{2}{2}\sum_{j\in I} v(\sigma,j)-v(\sigma,k)\right),
    \qquad \sigma=\tau\triangle\{k\}.
    \]
    
    After $t$ steps from a unit initial state $v_0$, the position probability at a vertex is the sum of the squared magnitudes of the coin amplitudes of $W_s^t v_0$ there. Is the long-time Cesàro average of these probabilities uniform on the vertices for every spin configuration $s$ and every unit initial state $v_0$?
    
    By Wang’s spectral criterion, the equivalent question uses the position weight
    
    \[p_v(\tau)=\sum_{k\in I}|v(\tau,k)|^2.\]
    
    For every $s$, every $\lambda\in\mathbb{C}$ and every nonzero $v$ satisfying $W_s v=\lambda v$, is this weight constant on the four vertices?

## Source or original work

    Ce Wang, Spectral Criterion for Disorder-Free Localization of Quantum Walks on Hypercube: QBN Approach, arXiv:2609.07267v1 (7 September 2026). Page fifteen, the final paragraph of Section Four, subsection One, immediately before the conclusion, where Wang includes dimension two in the conjectured absence of disorder-free localization. The disorder-free localization definition and spectral criterion are on page ten. The Grover coin and coupling are specified on page twelve.

## Definitions and assumptions

    The walk is on the two-dimensional hypercube and uses the Grover coin. Each vertex $\sigma$ has a spin sign $s_\sigma\in\{-1,1\}$ and coupling $\phi_\sigma=\pi|\sigma|/2$. The spin configuration is fixed during the walk.
