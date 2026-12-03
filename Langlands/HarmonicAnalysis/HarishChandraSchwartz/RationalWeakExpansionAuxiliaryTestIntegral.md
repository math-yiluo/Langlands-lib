# The integral between the two auxiliary parabolics of a test vector on an outer Levi

This module proves one support statement: the standard intertwining integral from
`P(aux(α, β))` to `P(aux(-α, β))`, applied to a test vector supported near the identity,
vanishes on the outer Levi subgroup `M(α)` outside `(P(aux(α, β)) ∩ M(α))(Q ∩ M(α))`. It is
the instance, for the auxiliary parabolics of `RationalWeakExpansionAuxiliaryParabolics`, of
the abstract statement `pairFamily_sourceTestVector_eval_eq_zero_of_levi` of the module
`CompactFamilyTestDual`; the group-theoretic hypotheses of that statement are the facts proved
in `RationalWeakExpansionAuxiliaryOuterCell`.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), V.1.1 (4), printed pp. 291–292 (one-based PDF pp. 57–58; `waldspurger-2003-plancherel`,
SHA-256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`). In the proof of
(4) the intertwining integral `J_{P̄'|P'}(π̌')` is applied to a section supported in
`P'(Ū' ∩ K)` and evaluated at `1` in the model of induction in stages. In
the notation of `RationalWeakExpansionAuxiliaryOuterCell`, with `α` the outer cocharacter
(`P(α) = P' = M'U'`) and `P(β) = s·P`, the parabolics `P(aux(α, β))` and `P(aux(-α, β))` are
`P_s = (M' ∩ s·P)U'` and `P̃_s = (M' ∩ s·P)Ū'`, and the integral of this module is the
common-Levi integral `J_{P̃_s|P_s}` of IV.1 (printed p. 278). The module records the support of
its restriction to `M'` on a test vector, a derived lemma for that computation; the source
does not state it separately.

## Setting

- `F` is a nonarchimedean local field, `G` a group scheme over `F` that is affine and locally
  of finite type, connected reductive (`hG`), and `i : T → G` a maximal split torus (`hi`).
- `α` and `β` are cocharacters of `T`; write `ψ₊ = aux(α, β)` and `ψ₋ = aux(-α, β)` (as
  cocharacters of `G` through `i`), and `M(α)` for the Levi subgroup of `α` on `G(F)`.
- `χ` is a cocharacter of `G` whose Levi subgroup is that of `ψ₊` and of `ψ₋` (`hψ`, `hψ'`),
  so that `P(ψ₊)` and `P(ψ₋)` have the common Levi subgroup `M = levi χ`; `A` is a smooth
  complex representation of `M`.
- `K` is a compact open subgroup of `G(F)` (it fixes the Haar measures of the integral) and
  `hδ` the squared-modulus compatibility of the pair `(P(ψ₊), P(ψ₋))`.
- `J = pairFamily χ K hK ψ₊ hψ ψ₋ hψ' hδ A z` is the standard integral from `P(ψ₊)` to
  `P(ψ₋)` on the normalized induction of the twist `A ⊗ z` (`z` an unramified parameter in
  the full domain of convergence `pairFullDomainRegion χ K hK ψ₊ hψ ψ₋ A`), read as the
  function on `G(F)` that represents it (`eval`).
- `Q` is a compact open subgroup of `G(F)` that is an outer test subgroup for `α` and `β`
  (`IsOuterTestSubgroup i α β Q`, defined in `RationalWeakExpansionAuxiliaryOuterCell`), and
  `v` is a vector of `A ⊗ z` fixed by the normalized inflated action of `P(ψ₊) ∩ Q`.
- `f = sourceTestVector … Q hQ v hv` is the vector of the normalized induction from `P(ψ₊)`
  supported on `P(ψ₊)Q`. At `p k` with `p ∈ P(ψ₊)` and `k ∈ Q`, its value is
  `δ_{P(ψ₊)}^{1/2}(p) · (A ⊗ z)(m(p)) v`, where `m(p) ∈ M` is the Levi projection.
  The positive half-modulus is evaluated at `m(p)` in `leviInflatedInducingRepresentation`.

## Statement

`pairFamily_auxiliaryTestVector_eval_eq_zero`: for every `m ∈ M(α)` that is not a product
`p k` with `p ∈ P(ψ₊) ∩ M(α)` and `k ∈ Q ∩ M(α)`, `(J f)(m) = 0`.

## Proof

Apply `pairFamily_sourceTestVector_eval_eq_zero_of_levi` with the semidirect decomposition
`P(α) = M(α) ⋉ U(α)` (`decomposition`) and `Ū = U(-α)`. Its hypotheses are, in order:

- `U(α) ⊆ P(ψ₊) ⊆ P(α)`: `outerRadical_le_auxiliaryParabolic` and
  `auxiliaryParabolic_le_outer`;
- `P(α) ∩ U(-α) = 1`: `eq_one_of_mem_outerParabolic_of_mem_negRadical`;
- `M(α)` normalizes `U(-α)`: `outerLevi_conj_mem_negRadical`;
- every point of `Q` is a product of a point of `Q ∩ P(α)` and a point of `Q ∩ U(-α)`:
  `IsOuterTestSubgroup.exists_mul_negRadical`;
- the `M(α)`-component of a point of `Q ∩ P(α)` lies in `Q`:
  `IsOuterTestSubgroup.projection_mem`;
- every point of `U(ψ₋)` is a product `n u` with `n ∈ P(ψ₊)` and `u ∈ U(-α)`:
  `auxiliary_exists_mul_outer`.
