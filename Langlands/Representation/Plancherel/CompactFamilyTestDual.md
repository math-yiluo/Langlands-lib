# The reverse integral of a test section represents the value at one

This module has five parts. Two preliminary parts are generic: a test section
is determined by its value and its support, and the compact pairing is
invariant under right translation of both sections by the same point of `K`.
The first main part combines the
exact adjunction of the actual common-Levi intertwining integrals (module
`ActualCommonLeviIrreducibleAdjunction`) with the compact pairing against test
sections (module `CompactPictureTestPairing`). The result: the reverse integral of a test section
of the contragredient, supported on `(P_G(ψ') ∩ K) Q`, represents the linear
form `s ↦ x̌((J s)(1))` up to the mass of that support, on the sections `s`
whose image `J s` under the forward integral is right invariant under `Q`.
The second main part records the properties of the test vector `sourceTestVector`
(module `StandardIntertwiningNonvanishing`) and of its standard integral that
this needs and that the later computation of the scalar uses: its compact
picture is such a test section; its integral is right invariant under `Q`, has
the value `ν(S) v` at `1`, and vanishes on a Levi subgroup `M_b` of a larger
parabolic subgroup outside `(P_G(ψ) ∩ M_b)(Q ∩ M_b)`.
The third main part shows that the compact pictures and the compact form of
the integrals commute with right translation by `K`, so that right invariance
under a subgroup of `K` passes through the integral.

## Source

Waldspurger uses the induced pairing with a dual section supported in
`P'(Ū' ∩ K)` in the computation of V.1.1 (4). See *La formule de Plancherel
pour les groupes p-adiques d'après Harish-Chandra* (2003),
`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`, printed p. 292
(one-based PDF p. 58). The Library's computation uses the adjunction of
IV.1 (11), printed p. 283 (one-based PDF p. 49), to move the intertwining
integral to the dual test section. This module gives the compact-picture
calculation for two parabolics with a common Levi.

## Setting

As in `ActualCommonLeviIrreducibleAdjunction`: `F` is a nonarchimedean local
field, `G` a connected reductive group over `F` (`hG`), and `χ`, `ψ`, `ψ'`
cocharacters with equal centralizers (`hψ`, `hψ'`), so that `P_G(ψ)` and
`P_G(ψ')` have the common Levi subgroup `M = levi χ`. Let `A` be a smooth
complex representation of `M` with nonzero coefficient space and `K` a compact open subgroup of `G(F)`
with `G(F) = P_G(ψ)(F) K = P_G(ψ')(F) K` (`hψK`, `hψ'K`), and `hδ`, `hδ'` are
the squared-modulus compatibilities of the pair and of the reverse pair.

- `J = compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z` is the forward
  integral from `P_G(ψ)` to `P_G(ψ')` at `z`, read on compact-picture sections
  over `K`; `z` lies in its full domain of convergence
  (`pairFullDomainRegion χ K hK ψ hψ ψ' A`).
- `Ĵ = compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A^∨ z⁻¹` is the reverse
  integral on the smooth contragredient `A^∨` at `z⁻¹`, which lies in the full
  domain of convergence of the reverse integral (`hz'`).
- Both integrals use the Haar measures fixed by `K`, as described in
  `ActualCommonLeviIrreducibleAdjunction`.
- `⟨·,·⟩ = compactPictureDualPairing` is the integral over `K`, for the Haar
  probability measure `μ_K = CompactInduction.measure K hK`, of the evaluation
  pairing of a section for `A` and a section for `A^∨`.

## Results

### Uniqueness of test sections

`compactPicture_eq_of_test` is stated for an abstract semidirect decomposition
`P = M ⋉ U` of subgroups of a topological group `H` (`h`), an open subgroup `K`
of `H`, a smooth representation `A` of `M`, a subgroup `Q` of `K` and a vector
`x` of `A`. Two compact-picture sections `f`, `f'` (restrictions to `K` of
sections of the induction from `P`) that both take the value `x` at every point
of `Q` and both vanish at the points of `K` outside `(P ∩ K) Q`
(`compactTestSupport P K Q`) are equal. Its proof compares the two sections
pointwise: at `p q` with `p ∈ P ∩ K` and `q ∈ Q`, the covariance of compact
pictures (`eval_covariant`) gives `f(p q) = σ_K(p) x = f'(p q)`, where `σ_K` is the
action of `P ∩ K` on `A` through the projection to `M`; off `(P ∩ K) Q` both vanish.

### Invariance of the compact pairing

In the same abstract setting, with `H` a nonarchimedean topological group with
its Borel structure and `K` compact:

- `compactInductionMeasure_isMulRightInvariant`: the Haar probability measure
  `μ_K = CompactInduction.measure K hK` of `K` is right invariant.
- `compactPictureDualPairing_compactPictureAction`: for `k ∈ K`, a
  compact-picture section `φ` for `A` and one `φ̌` for `A^∨`,
  `⟨R(k) φ, R(k) φ̌⟩ = ⟨φ, φ̌⟩`, where `R(k) = compactPictureAction … k` is
  right translation by `k` on `K`.
- `compactPictureDualPairing_smul_right`: for `c ∈ ℂ`,
  `⟨φ, c φ̌⟩ = c ⟨φ, φ̌⟩`.

### The reverse integral of a test section

- `compactPictureDualPairing_compactFamily_test`: assume in addition that the
  twist `A ⊗ z` is admissible and that both normalized inductions of `A ⊗ z`
  are irreducible. Let `Q` be an open subgroup of `K`, `x̌` a smooth linear form
  on `A`, and `f̌` a compact-picture section of the contragredient for
  `P_G(ψ')` with `f̌(q) = x̌` for `q ∈ Q` and `f̌(k) = 0` for `k ∈ K` outside
  `(P_G(ψ')(F) ∩ K) Q` (the set `compactTestSupport (parabolic ψ') K Q`). Then
  for every compact-picture section `s` for `P_G(ψ)` such that `J s` is right
  invariant under `Q` (`(J s)(k q) = (J s)(k)` for `k ∈ K`, `q ∈ Q`),

  `⟨s, Ĵ f̌⟩ = μ_K((P_G(ψ')(F) ∩ K) Q) · x̌((J s)(1))`.

### Test vectors

Here `Q` is a compact open subgroup of `G(F)` and `v` is a vector of the
twist `A ⊗ z` fixed by the normalized inflated action of `P_G(ψ)(F) ∩ Q`.
Write `P = P_G(ψ)(F)` and `m(p) ∈ M` for the Levi projection. The section
`f = sourceTestVector` of the normalized induction is supported on `P Q`.
At `p k` with `p ∈ P`, `k ∈ Q`, its value is
`δ_P^{1/2}(p) · (A ⊗ z)(m(p)) v`. This is the action of
`leviInflatedInducingRepresentation` on the full parabolic, with the
positive half-modulus evaluated at `m(p)`.

- `compactEquiv_sourceTestVector_eval_of_mem`: the compact picture
  `compactEquiv … f` (restriction to `K`) takes the value `v` at every point
  of `Q ∩ K` (as a subgroup of `K`, `Q.subgroupOf K`).
- `compactEquiv_sourceTestVector_eval_eq_zero`: if `Q ≤ K`, the compact
  picture vanishes at the points of `K` outside `(P_G(ψ)(F) ∩ K) Q`
  (`compactTestSupport (parabolic ψ) K (Q.subgroupOf K)`).

So, for `Q ≤ K`, the compact picture of `sourceTestVector` for the
contragredient at `z⁻¹` is a section `f̌` as in
`compactPictureDualPairing_compactFamily_test`, with `x̌ = v`.

For the forward integral `J = pairFamily χ K hK ψ hψ ψ' hψ' hδ A z` (in the
full domain of convergence) and `Jf` the function on `G(F)` that represents
`J f`:

- `pairFamily_sourceTestVector_eval_mul`: `Jf(g k) = Jf(g)` for `g ∈ G(F)`,
  `k ∈ Q`.
- `pairFamily_sourceTestVector_eval_one`: if `Q` has the factorization
  `Q = (Q ∩ U_G(ψ⁻¹))(Q ∩ M)(Q ∩ U_G(ψ))` of each of its points
  (`HasOppositeIwahoriFactorization ψ Q`), then
  `Jf(1) = ν(S) · v`, where `S = sourceTestOrbit (radical ψ) (radical ψ') Q`
  is the image of `Q ∩ U_G(ψ')` in `(U_G(ψ) ∩ U_G(ψ')) \ U_G(ψ')` and
  `ν = pairQuotientMeasure K hK ψ ψ'` is the quotient measure of the integral.
- `pairFamily_sourceTestVector_eval_eq_zero_of_levi`: let
  `P_b = M_b ⋉ U_b` be a semidirect decomposition with
  `U_b ≤ P_G(ψ)(F) ≤ P_b`, and `Ū` a subgroup normalized by `M_b` with
  `P_b ∩ Ū = 1`, such that every point of `Q` is a product of a point of
  `Q ∩ P_b` and a point of `Q ∩ Ū`, the projection to `M_b` of every point of
  `Q ∩ P_b` lies in `Q`, and every point of `U_G(ψ')(F)` is a product `n u`
  with `n ∈ P_G(ψ)(F)` and `u ∈ Ū`. Then `Jf(m) = 0` for every `m ∈ M_b`
  outside `(P_G(ψ)(F) ∩ M_b)(Q ∩ M_b)`.

### Right translation by `K`

In the setting of the first main part (one integral `J` from `P_G(ψ)` to
`P_G(ψ')` at a parameter `z` of its full domain of convergence):

- `compactEquiv_translate`: the compact picture `compactEquiv` (restriction to
  `K`) carries right translation by `k ∈ K` on the twisted induction to right
  translation by `k` on the compact picture.
- `compactFamily_eq_compactEquiv` writes `J f` as
  `κ_{ψ'} (pairFamily … z (κ_ψ⁻¹ f))`, where `κ_ψ` and `κ_{ψ'}` are the
  source and target `compactEquiv` charts at `z`.
- `compactFamily_compactPictureAction`: `J(R(k) f) = R(k)(J f)` for `k ∈ K`.
- `compactFamily_eval_mul_of_eval_mul`: if `f(k q) = f(k)` for all `k ∈ K` and
  all `q` in a subgroup `Q` of `K`, then `(J f)(k q) = (J f)(k)` as well.

## Proof

For the uniqueness of test sections see above. Right invariance of `μ_K`:
`Measure.map_right_mul_eq_modularCharacterFun_smul` writes the image of `μ_K`
under right translation by `g` as `Δ(g) μ_K` for the modular character `Δ`;
comparing the total masses (both `1`) gives `Δ(g) = 1`. The invariance of the
pairing then follows from `integral_mul_right_eq_self`: the integrand of the
left side at `k'` is the integrand of the right side at `k' k`. Linearity in
the dual section: the integrand at `k` is `(c φ̌(k))(φ(k)) = c · φ̌(k)(φ(k))`
(`LinearMap.map_smul₂`), and `integral_const_mul` takes `c` out of the
integral.

The adjunction `compactFamily_adjunction_of_irreducible` gives
`⟨s, Ĵ f̌⟩ = ⟨J s, f̌⟩`. Since `J s` is right invariant under `Q` and `f̌` is a
test section on `(P_G(ψ')(F) ∩ K) Q` with value `x̌`,
`compactPictureDualPairing_eq_of_test` evaluates the right side as
`μ_K((P_G(ψ')(F) ∩ K) Q) · x̌((J s)(1))`.

For the test vector, `sourceTestVector_eval_mul` at `p = 1` gives the value
on `Q`, and `sourceTestVector_eval_eq_zero` the vanishing: if a point `k` of
`K` is `p q` with `p ∈ P_G(ψ)(F)` and `q ∈ Q ≤ K`, then `p = k q⁻¹ ∈ K`, so
`k ∈ (P_G(ψ)(F) ∩ K) Q`.

The three properties of `Jf` apply the corresponding results of the module
`CompactPictureTestPairing` (`HasIntegral.eval_mul_sourceTestVector`,
`HasIntegral.eval_eq_zero_sourceTestVector_of_levi`) and of
`StandardIntertwiningNonvanishing` (`HasIntegral.eval_one_sourceTestVector`) to
the integral representation `pairFamily_spec` of `J f`. For the value at `1`,
the local product property of `Q` comes from
`hasSourceLocalProduct_of_commonCentralizer` and the finiteness of `ν(S)` from
the compatibility of `ν` with the Haar measures
(`IsCompatible.compactOpenQuotientOrbit_mass`).

Restriction of an induced function to `K` commutes with right translation
by `K`, giving `compactEquiv_translate` by pointwise equality. Its inverse
is equivariant because it is an equivalence. The definition of
`compactFamily` gives the chart formula in `compactFamily_eq_compactEquiv`.
`compactFamily_compactPictureAction` uses equivariance of these charts and
the intertwining property of `pairFamily` (`IntertwiningMap.isIntertwining`).
For `compactFamily_eval_mul_of_eval_mul`, the right invariance of `f` says
`R(q) f = f`, hence `R(q)(J f) = J(R(q) f) = J f`.
