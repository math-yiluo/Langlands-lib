# Tempered bounds for scalar coefficients of normalized induction

This module collects the analytic input on the inducing representation used by the
open-chamber opposite intertwiner and proves the pointwise tempered bound for scalar
coefficients of smooth vectors of normalized induction.

## Contents

- `leviFinite P σ`: the `K ∩ M`-finite vectors of `σ` (`mem_leviFinite_iff` identifies
  membership with `Langlands.Analysis.IsOrbitFinite`, the form used in
  `TemperedOppositeIntertwiningStatement`).
- `realPart P ν`: the real linear form `H ↦ Re ν(H)` on `𝔞`.
- `majorant P d η y = exp (-(η + ρ)(H_P(y))) · Ξ_M(m_P(y))`, the function whose
  integrability over `N̄` is `OppositeRadicalXiMajorantStatement`.
- `isUnitary_of_tempered`, `isAdmissibleLC_of_tempered`, `isTemperedXi_of_tempered`:
  irreducible tempered inducing data on an inner-type group are unitary, admissible for
  `K ∩ M` (`isAdmissibleLC_of_isUnitaryOnZeroGroup`), and their `K ∩ M`-finite matrix
  coefficients satisfy the `Ξ`-bound (`temperedLpXi`, Harish-Chandra's characterization of
  tempered representations by the `Ξ`-bound on their `K`-finite matrix coefficients).
- `exists_xi_bound`: for a fixed `K ∩ M`-finite `z` and a finite-dimensional space `W` of
  `K ∩ M`-finite vectors, `|⟪z, σ(m) w⟫| ≤ C ‖w‖ Ξ_M(m)` uniformly for `w ∈ W`
  (sum of the `Ξ`-bounds over a basis).
- `exists_norm_inner_le_majorant`: if `F` is a smooth vector of the normalized induction with
  `F(k) ∈ W` for all `k ∈ K`, then `|⟪z, F(y)⟫| ≤ C · majorant P d (Re ν) y` for all `y`.

## Proof of the tempered bound

Write `y = k s` with `k ∈ K` and `s` in the inducing subgroup (`compactPart`,
`inducingPart`). Covariance gives `F(y) = e^{-(ν+ρ)(H)} σ(m)⁻¹ F(k)` with `H` the split
coordinate and `m` the `M`-part of `s`. The norm of `F` is bounded on the compact group `K`,
`exists_xi_bound` bounds `|⟪z, σ(m)⁻¹F(k)⟫|` by `C ‖F(k)‖ Ξ_M(m⁻¹)`, and
`Ξ_M(m⁻¹) = Ξ_M(m)` (`sphericalXi_inversion`). This is the estimate behind the convergence
of the intertwining integrals in Wallach, *Real Reductive Groups I* (1988), Lemma 5.3.1,
printed p. 144, and Borel–Wallach (2000), IV.4.2, printed p. 84.
