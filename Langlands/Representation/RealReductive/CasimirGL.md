# The Casimir element of `𝔤𝔩_n(ℂ)`

Module: `Langlands.Representation.RealReductive.CasimirGL`, namespace
`Langlands.RealReductive.DiracGL`.

For a representation `ρ` of `𝔤𝔩_n(ℂ)` let `C = ∑_{p,q} ρ(E_pq) ρ(E_qp)`.

* `casimir_hw`: on a highest weight vector `w` of weight `μ`
  (`Langlands.Archimedean.GLPRV.IsHighestWeightVector`),
  `C w = (∑_p μ_p² + ∑_{p<q} (μ_p - μ_q)) w`. For `p < q`,
  `ρ(E_pq) ρ(E_qp) w = ρ([E_pq, E_qp]) w + ρ(E_qp) ρ(E_pq) w = (μ_p - μ_q) w`; for `p > q`
  the term vanishes; for `p = q` it is `μ_p² w`.
* `casimir_commute`: `C` commutes with every `ρ(Z)`. For matrix units this is
  `casimir_commute_single`, where the commutator terms `ρ([E_ab, E_pq]) ρ(E_qp) +
  ρ(E_pq) ρ([E_ab, E_qp])` cancel in the double sum (`lie_single_single`); the general case
  follows by expanding `Z` in matrix units (`rho_expand`).
* Frame sums: for a complex linear `L : 𝔤𝔩_n(ℂ) → End W`,
  `sum_pFrameFin_sq`: `∑_a L(x_a)² = ∑_{p,q} L(E_pq) L(E_qp)` and
  `sum_kFrameFin_sq`: `∑_i L(y_i)² = -∑_{p,q} L(E_pq) L(E_qp)`, from `sum_frame_bilin` and
  `sum_kframe_bilin` (the latter from `complex_expansion_k`) applied to the bilinear map
  `mulBilin L`, `(U, V) ↦ L(U) L(V)`.
* `sum_lt_sub`: `∑_{p<q} (μ_p - μ_q) = 2 ∑_p μ_p ((n - 1)/2 - p)`, so the Casimir value is
  `‖μ + ρ‖² - ‖ρ‖²`.
