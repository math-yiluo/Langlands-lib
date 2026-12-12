# Representing vectors for the scalar opposite integrals

Let `(P, σ, ν)` be open-chamber Langlands data on an inner-type group and let `represent`
assign to each Harish-Chandra vector `x` of the normalized induction a smooth representative
`F_x` compatible with the `K`-action (as provided by `NormalizedInductionSmoothComparisonStatement`).

## Contents

- **Orbit.** `orbitSpan x`, the span of the `K`-orbit of `x`, is finite-dimensional;
  `valueSpace` (the image of `orbitSpan x` under `a ↦ F_a(1)`) contains every value
  `F_a(k)`, `a ∈ orbitSpan x`, `k ∈ K` (`apply_mem_valueSpace`, since `F_a(k) = F_{k⁻¹a}(1)`),
  and is a finite-dimensional space of `K ∩ M`-finite vectors (`valueSpace_le_leviFinite`).
  This is Wallach (1988), Lemma 5.3.2, printed p. 145, in the form needed here.
- **Integrability.** `exists_integrable_bound`: for `a ∈ orbitSpan x`, `w` `K ∩ M`-finite and
  `C ⊆ G` compact there is an integrable `h` on `N̄` with `|⟪w, F_a(g n̄)⟫| ≤ h(n̄)` for all
  `g ∈ C`. The tempered bound `exists_norm_inner_le_majorant` reduces this to the
  majorant, and `OppositeRadicalXiMajorantStatement` gives its integrability uniformly on
  compacta. `integrable_inner_apply_mul` is the case `C = {g}` (Wallach 1988, Lemma 5.3.1(1),
  printed p. 144).
- **Levi.** `integral_inner_mul_zeroLevi`: for `m ∈ M`,
  `∫ ⟪w, F(y m n̄)⟫ dn̄ = ∫ ⟪σ(m) w, F(y n̄)⟫ dn̄`, since conjugation by `m` preserves Haar
  measure on `N̄` (the modulus `e^{-2ρ(H(m))}` is `1`, `OppositeRadicalConjugationStatement`).
- **Representing.** `leviHC P σ` is the Harish-Chandra space of `σ` for `M`, which consists
  of `K ∩ M`-finite vectors. `scalarIntegral represent μ a g w = ∫ ⟪w, F_a(g n̄)⟫ dμ(n̄)`.
  `exists_representing`: for each `a` there is `y ∈ leviHC` with
  `⟪w, y⟫ = scalarIntegral a 1 w` for all `w ∈ leviHC`.

## Proof of `exists_representing`

`functional a` is the linear functional `w ↦ conj (scalarIntegral a 1 w)` on `leviHC`, and
`commonKernel x` is the intersection of the kernels of `functional a` over
`a ∈ orbitSpan x`. Two properties of this subspace are proved:

- it is stable under `K ∩ M` (`commonKernel_action`): for `c ∈ K ∩ M`,
  `scalarIntegral a 1 (σ(c) w) = scalarIntegral (c⁻¹ · a) 1 w` by the `Levi` identity
  together with `K`-equivariance of `represent`, and `c⁻¹ · a` stays in `orbitSpan x`;
- it has finite codimension (`finiteDimensional_quotient_commonKernel`): the scalar
  integral is linear in `a`, so the kernel of the finitely many functionals attached to a
  basis of `orbitSpan x` is contained in `commonKernel x`.

The inducing representation is unitary and admissible for `K ∩ M`, so
`compactFiniteFunctionals` (module `CompactFiniteFunctionals`) represents every linear
functional on `leviHC` that vanishes on such a subspace by inner product with a vector of
`leviHC`; conjugating gives `⟪w, y⟫ = scalarIntegral a 1 w`.

This replaces the vector-valued integral `∫ F(n̄) dn̄` of Wallach (1988), §5.3.1, printed
p. 144, which need not converge absolutely for unitary `σ` throughout the open chamber; only
the scalar integrals against `K ∩ M`-finite vectors are used.
