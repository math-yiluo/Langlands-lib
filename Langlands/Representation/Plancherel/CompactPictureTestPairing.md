# Compact pairings against test sections supported on `(P ∩ K) Q`

This module computes the compact pairing of a section of a compact-picture
induced representation with a test section of the contragredient that is
supported on `(P ∩ K) Q` for a small open subgroup `Q` of `K`. It also
describes a function `Jf` on `G` representing the standard intertwining
integral of the test vector `sourceTestVector` (supported on `P Q`): `Jf` is
right invariant under `Q` on `G`, and, for a Levi subgroup `M_b` of a larger
parabolic subgroup, its restriction to `M_b` is right invariant under
`Q ∩ M_b` and vanishes off `(P ∩ M_b)(Q ∩ M_b)`.

It is a lemma for the computation of the scalar coefficients in Waldspurger,
*La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), V.1.1 (4) (printed pp. 291–292, one-based PDF pp. 57–58; the
supported-vector computation is on printed p. 292, PDF p. 58). There, a linear
form on an induced representation is written as the pairing with a vector of
the contragredient supported on `P'(Ū' ∩ K)`; this module records a derived
compact-picture analogue of the pairing identity for such a vector.

## Setting

`G` is a nonarchimedean topological group (`NonarchimedeanGroup`), locally
compact and second countable, with its Borel σ-algebra. `P = M ⋉ U` is a semidirect
decomposition (`h : IsSemidirectDecomposition P M U`), and `K` is a compact
open subgroup of `G` (`K` open, `hK : IsCompact K`). No closedness of `P` or
`M` is assumed, and the subgroup `P ∩ K` of `K` need not be compact. For a
smooth representation `A` of `M`, the representation
`compactPictureInducingRepresentation h K A` of `P ∩ K` is by definition the
pullback of `A` along the Levi projection `P → M` (restricted to `P ∩ K`):
`p ∈ P ∩ K` acts by `A(π(p))`, where `π` is the projection of the semidirect
decomposition. A section in `CompactInductionPicture h K A` is a smooth
function on `K` satisfying `φ(p k) = A(π(p)) φ(k)` for `p ∈ P ∩ K`. (The
Library theorem `normalized_compactPictureInducing_eq` identifies this action
with the restriction to `P ∩ K` of the normalized inducing action when `U` and
`P` are closed and `K` is compact; that comparison is not used here.) The
compact pairing `compactPictureDualPairing h K hK A φ φ̌` is

`⟨φ, φ̌⟩ = ∫_K φ̌(k)(φ(k)) dk`

for the Haar probability measure `CompactInduction.measure K hK` on `K`.

## Definitions

- `compactTestSupport P K Q`, for a subgroup `Q` of `K`, is the set
  `(P ∩ K) Q = { p q : p ∈ P ∩ K, q ∈ Q }` of points of `K`.

## Results

- `isOpen_compactTestSupport` (for a topological group `G`): if `Q` is open in
  `K`, then `(P ∩ K) Q` is open in `K`.
- `compactPictureDualPairing_eq_of_test`: let `Q` be an open subgroup of `K`,
  let `φ` be a compact-picture section for `A` that is right invariant under
  `Q` (`φ(k q) = φ(k)` for `q ∈ Q`, `k ∈ K`), and let `φ̌` be a compact-picture
  section for the smooth contragredient of `A` with `φ̌(q) = x̌` for every
  `q ∈ Q` and `φ̌(k) = 0` for `k ∉ (P ∩ K) Q`. Then

  `⟨φ, φ̌⟩ = μ_K((P ∩ K) Q) · x̌(φ(1))`,

  where `μ_K` is the Haar probability measure on `K`.

## Proof

The integrand `k ↦ φ̌(k)(φ(k))` equals the indicator of `(P ∩ K) Q` times the
constant `x̌(φ(1))`. Off `(P ∩ K) Q`, `φ̌` vanishes. At `k = p q` with
`p ∈ P ∩ K`, `q ∈ Q`, covariance (`eval_covariant`) gives
`φ̌(p q) = A^∨(π(p)) x̌` and `φ(p q) = A(π(p)) φ(q) = A(π(p)) φ(1)`, so the
pairing is `x̌(A(π(p))⁻¹ A(π(p)) φ(1)) = x̌(φ(1))`. The integral of the indicator of the open,
hence measurable, set `(P ∩ K) Q` against `μ_K` is its measure
(`integral_indicator_const`).

## Standard integrals of the test vector on a Levi subgroup

### Setting

For the group lemma, `G` is any group. `P_b = M_b ⋉ U_b` is a semidirect
decomposition (`hb : IsSemidirectDecomposition P_b M_b U_b`), `P` a subgroup
with `U_b ≤ P ≤ P_b`, `Ū` a subgroup with `P_b ∩ Ū = 1` (`hdisj`) that is
normalized by `M_b` (`hnorm`: `m⁻¹ u m ∈ Ū` for `m ∈ M_b`, `u ∈ Ū`), and `Q` a
subgroup such that every `k ∈ Q` is a product `k₁ k₂` with `k₁ ∈ Q ∩ P_b` and
`k₂ ∈ Q ∩ Ū` (`hQ`), and such that the Levi projection of `P_b` maps
`Q ∩ P_b` into `Q` (`hQM`).

In the intended application `P_b = P'` is the parabolic subgroup with Levi
factor `M'` and radical `U'`, `Ū = Ū'` is the opposite radical, `P = P_s` is
the parabolic subgroup `(M' ∩ s·P) U'` of Waldspurger V.1 (printed p. 288),
`Q` is a small compact open subgroup with an Iwahori factorization, and the
target radical `U(P̃_s)` of `P̃_s = (M' ∩ s·P) Ū'` is `(M' ∩ s·U) Ū'`.

For the remaining results, `G` is a locally compact nonarchimedean group,
`P = M ⋉ U` a semidirect decomposition with `U` closed (`h`, `hU`), `U'` a
subgroup (the target radical), `A` a smooth representation of `M`, `Q` a
compact open subgroup of `G`, and `v ∈ A` a vector fixed by `P ∩ Q` through
`leviInflatedInducingRepresentation h hU A`. The vector `sourceTestVector h hU
A Q hQ v hv` of the normalized induced representation is supported on `P Q`
and has the value `v` on `Q` (module `StandardIntertwiningNonvanishing`).
`ν` is a measure on the quotient `(U ∩ U') \ U'`, and
`HasIntegral h hU U' A ν f Jf` says that `Jf(g)` represents the integral of
`u' ↦ f(u' g)` over `(U ∩ U') \ U'` for every `g` (module
`StandardIntertwiningIntegral`).

### Results

- `IsSemidirectDecomposition.exists_mul_of_mul_mem`: if `m ∈ M_b`, `n ∈ P`,
  `u ∈ Ū` and `n u m ∈ P Q` (only `P ≤ P_b`, `hdisj`, `hnorm` and `hQ` are
  used), then `m = p' k₁` with `p' ∈ P`, `k₁ ∈ Q ∩ P_b`, and `m⁻¹ u m ∈ Q`.
  `IsSemidirectDecomposition.conj_mem_of_mul_mem` is its second part.
- `IsSemidirectDecomposition.levi_mem_mul_of_mul_mem` (group lemma): if
  `m ∈ M_b`, `x = n u` with `n ∈ P` and `u ∈ Ū`, and `x m ∈ P Q`, then
  `m ∈ (P ∩ M_b)(Q ∩ M_b)`.
- `sourceTestVector_eval_mul_right`: the test vector is right invariant under
  `Q`: `f(x k) = f(x)` for `k ∈ Q`.
- `HasIntegral.eval_mul_sourceTestVector`: if `M` is closed and `Jf`
  represents the standard integral of the test vector, then
  `Jf(g k) = Jf(g)` for `k ∈ Q`.
- `HasIntegral.eval_eq_zero_sourceTestVector`: if `M` is closed, then
  `Jf(g) = 0` for every `g` such that no `x g` with `x ∈ U'` lies in `P Q`.
- `HasIntegral.eval_eq_zero_sourceTestVector_of_levi`: in addition assume
  the hypotheses of the group lemma for subgroups `P_b, M_b, U_b, Ū` of `G`,
  and that every point of `U'` is a product `n u` with `n ∈ P` and `u ∈ Ū`.
  Then `Jf(m) = 0` for every `m ∈ M_b` outside `(P ∩ M_b)(Q ∩ M_b)`.

Under the hypotheses of the last result, these results say that the
restriction of `Jf` to `M_b` is right invariant under `Q ∩ M_b` and vanishes
off `(P ∩ M_b)(Q ∩ M_b)`. This module proves nothing about the value `Jf(1)`.
That value is computed by `HasIntegral.eval_one_sourceTestVector` (module
`StandardIntertwiningNonvanishing`) under further hypotheses: `M` is closed,
the quotient `(U ∩ U') \ U'` carries its Borel σ-algebra, every point of `U'`
lying in `P Q` is a product `a q` with `a ∈ U` and `q ∈ Q ∩ U'`
(`HasSourceLocalProduct P U U' Q`), and the image `S` of `Q ∩ U'` in
`(U ∩ U') \ U'` has finite measure `ν(S) < ∞`. Under these hypotheses
`Jf(1) = ((ν S).toReal : ℂ) • v`. The weaker factorization `x = n u` with
`n ∈ P` assumed above does not suffice for this value, since further cosets
can then contribute to the integral at `1`.

### Proofs

**Group lemma.** Write `x m = p k` with `p ∈ P`, `k ∈ Q`, and `k = k₁ k₂` with
`k₁ ∈ Q ∩ P_b`, `k₂ ∈ Q ∩ Ū`. Then `u m = n⁻¹ p k₁ k₂`, so
`z = (n⁻¹ p k₁)⁻¹ m` equals `k₂ (m⁻¹ u m)⁻¹`. The element `z` lies in `P_b`
(all of `n`, `p`, `k₁`, `m` do) and in `Ū` (by `hnorm`), so `z = 1` by
`hdisj`, that is, `m = p' k₁` with `p' = n⁻¹ p ∈ P`, and then
`k₂ = m⁻¹ u m`, so `m⁻¹ u m ∈ Q` (`exists_mul_of_mul_mem`). Apply the Levi
projection `π` of `P_b`: `π(m) = m` (`projection_levi`), so
`m = π(p') π(k₁)`. Here `π(k₁) ∈ Q ∩ M_b` by `hQM`, and `π(p') ∈ P ∩ M_b`
because `π(p')⁻¹ p' ∈ U_b ≤ P` (`projection_inv_mul_mem`).

**Right invariance.** The test vector is the published
`compactDoubleCosetSection` at `x = 1`, which is right invariant under `Q`
(`compactDoubleCosetSection_mul`). Hence the integrands of the standard
integral at `g k` and at `g` agree (`integrand_mk`), and the representing
vectors agree by uniqueness (`SmoothWeakIntegral.HasIntegral.unique`, with
`compactCofinal` and the smoothness of `A`).

**Vanishing.** If no `x g` with `x ∈ U'` lies in `P Q`, the integrand at `g`
is zero by `sourceTestVector_eval_eq_zero`, and the zero function has
representing vector `0` (`hasIntegral_zero`); uniqueness gives `Jf(g) = 0`.
For `m ∈ M_b` outside `(P ∩ M_b)(Q ∩ M_b)`, the group lemma shows that no
`x m` with `x ∈ U'` lies in `P Q`.

