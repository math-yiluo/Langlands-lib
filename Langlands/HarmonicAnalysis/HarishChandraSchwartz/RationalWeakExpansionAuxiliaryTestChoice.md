# Choices for the test-vector identity at one Weyl index

In the proof of Proposition V.1.1 (4), Waldspurger works at fixed `ω` with an ambient dual
section supported in `P'(Ū' ∩ K)` and uses the contraction of `a⁻¹(Ū' ∩ K)a` for
`a ∈ A_{M'}`. See *La formule
de Plancherel pour les groupes p-adiques d'après Harish-Chandra* (2003),
`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`, printed p. 292
(one-based PDF p. 58).

The Library's proof chooses a nonzero smooth inducing functional and a small compact open
subgroup `Q`, and works on an open convergence domain of unramified twists. This module gives
the existence of the functional and its fixing neighbourhood, the needed compact subgroup
properties, and the nonempty interior of the chain convergence domain. The theorem
`averageTestDualIdentity_of_cFactorRegularAt` makes the choices and passes them to
`averageTestDualIdentity_of_lowerTest`.

## Notation

As in `RationalWeakExpansionFactorBaseChange`, `RationalWeakExpansionLowerTestSection` and
`RationalWeakExpansionAuxiliaryLowerTestExistence`:
- `M_I` and `M_{I'}` are the standard Levis of `I` and `I'`, and `n` is a normalizer point with
  `n M_I n⁻¹ ⊆ M_{I'}`.
- `ζ`, `ζ'` are standard cocharacters for `I`, `I'`; `θ₊ = ζ'`, `θ_s` is the conjugated
  cocharacter of `(ζ, n)`, and `ψ₊` is the auxiliary cocharacter of `(ζ', θ_s)`.
- `B` is a smooth complex representation of `M_I(F)`. `ⁿB` is its conjugate on the Levi of
  `ψ₊` (`conjugateRep`) and `Č₊[B]` is the smooth dual of `ⁿB`.
- `L = M_{I'}` is the lower ambient group and `ι : L(F) → G(F)` is the inclusion of the points
  (`lowerPointHom`).
- `δ_N` is the modulus of the radical `U' = U_{I'}` on `M_{I'}(F)` (`standardRadicalModulus`).

## A generic projection lemma

`Langlands.Plancherel.exists_nhds_projection_fixed`: let `P = M ⋉ U` be a semidirect
decomposition in a topological group `G` with continuous Levi projection `pr`, and let `x` be a
vector of a smooth representation `A` of `M`. Then some identity neighbourhood `W` of `G`
satisfies `A(pr(p)) x = x` for every `p ∈ P ∩ W`.

Proof: `x` is fixed by an open subgroup `H` of `M`. Its preimage under `pr` is an open subgroup
of `P`, so it is the trace on `P` of an open set `O` of `G`. This `O` contains `1` and is the
required `W`.

## The functional and its fixing neighbourhood

- `exists_conjugateDual_ne_zero`: if `B` is nontrivial then `Č₊[B]` has a nonzero vector.
  Take `v ≠ 0` in `ⁿB`. The Levi of `ψ₊` is closed, so it has a cofinal family of compact open
  subgroups (`compactOpenCofinal_of_isClosed`). Hence some smooth functional is nonzero at `v`
  (`exists_smoothDual_ne_zero`).
- `exists_nhds_dualConjugate_fixed`: for every `x̌ ∈ Č₊[B]` there is an identity neighbourhood
  `W` of `G(F)` such that for every open subgroup `Q ⊆ W`, `x̌` is fixed by the Levi
  projections of the points of `P(ψ₊) ∩ Q`. This is the generic lemma applied to the
  decomposition of `P(ψ₊)` (`commonDecomposition`), whose projection is continuous
  (`projection_continuous`). This is the fixedness hypothesis of `exists_lowerTestSection`.

## The modulus and the outer test subgroups

- `exists_nhds_standardRadicalModulus`: some identity neighbourhood `W` of `G(F)` satisfies
  `δ_N(m) = 1` for every `m ∈ M_{I'}(F) ∩ W`. The kernel of `δ_N` is open
  (`isOpen_ker_standardRadicalModulus`), so it is the trace of an open set of `G(F)`, and that
  set contains `1`.
- `outerTestSubgroup_factor`: let `Q` be an outer test subgroup for `ζ'`
  (`IsOuterTestSubgroup`). Then every `k ∈ Q` is a product `k = ū (m u')` with
  `ū ∈ Ū'(F)`, `m ∈ M_{I'}(F) ∩ Q`, `u' ∈ U'(F)` and `m u' ∈ Q`.

  Proof: `IsOuterTestSubgroup.exists_mul_negRadical` writes `k⁻¹ = k₁ k₂` with `k₁` in
  `Q ∩ P(ζ')` and `k₂` in the radical of `-ζ'`. Let `p = k₁⁻¹ ∈ P(ζ') ∩ Q` and let `m` be its
  Levi projection. Then `m ∈ Q` (`IsOuterTestSubgroup.projection_mem`) and `m ∈ M_{I'}(F)`
  (`standardLeviPoints_eq_levi`). Put `u' = m⁻¹ p`, which lies in the radical of `ζ'`, that is
  in `U'(F)` (`standardUnipotentPoints_eq_radical`), and `m u' = p ∈ Q`. Put `ū = k₂⁻¹`, which
  lies in the radical of `-ζ'`, that is in `Ū'(F)`
  (`standardOppositeUnipotentPoints_eq_radical_neg`). Then `ū (m u') = k₂⁻¹ k₁⁻¹ = k`.

## The lower compact subgroup

Let `K` be an open subgroup of `G(F)` and `K'` the open subgroup of `L(F)` with
`K' = K ∩ M_{I'}(F)` (`leviSchemeCompact`; hypothesis `hlower`).

- `lowerPointHom_mem_iff`: `l ∈ K'` exactly when `ι(l) ∈ K`.
- `exists_lower_of_mem_levi`: a point `g ∈ K` in the Levi of `ζ'` is `ι(k)` for some `k ∈ K'`.
  The point is `ι` of its preimage under the identification of `L(F)` with the Levi of `ζ'`
  (`RepresentedDynamicTransport.pointEquiv`).
- `exists_lower_of_mem_parabolic`: if `K` has the parabolic factorization of a special compact
  subgroup (`HasParabolicFactorization`: `K ∩ P_J(F) = (K ∩ M_J(F))(K ∩ U_J(F))` for the
  standard parabolics), then every `p ∈ P(ζ') ∩ K` satisfies `ι(k)⁻¹ p ∈ U(ζ')` for some
  `k ∈ K'`.

  Proof: `p` lies in `P_{I'}(F)`, because it is the product of its Levi projection (in
  `M_{I'}(F)`) and a radical point (in `U'(F)`). The factorization writes `p = a b` with
  `a ∈ K ∩ M_{I'}(F)` and `b ∈ K ∩ U'(F)`. Then `a = ι(k)` by `exists_lower_of_mem_levi`, and
  `ι(k)⁻¹ p = b`.

## The special compact subgroup

Let `K` be a special vertex compact subgroup (`IsSpecialVertexCompact`).

- `hasParabolicFactorization_of_special`: `K` has the parabolic factorization; it is one of the
  special compact properties (`SpecialCompactProperties`).
- `splitsAlong_of_special`: for cocharacters `t`, `m` of the maximal split torus whose
  centralizers in `G` are equal, `K` splits along `t` and `m`
  (`CommonLeviSplitting.SplitsAlong`). This is `CommonLeviSplitting.specialCompactSplitsAlong`.
  Its root hypothesis says that `t` and `m` pair to zero with the same relative roots, which
  follows from the equality of centralizers (`latticePairing_eq_zero_iff_of_centralizer_eq`).

## The convergence domain of the test-vector chain

`chainDomain_interior_nonempty_of_squareIntegrable`: let `π` be an irreducible admissible
representation of `M_I(F)` that is square integrable modulo the split centre, let `K` be a
special vertex compact subgroup with `G(F) = P_∅(F) K`, and let `K` be compact. Then the
convergence domain `chainDomain` of the test-vector chain, built from the conjugates of `π` and
of its smooth dual to the Levi of `θ_s` (`thetaConjugateRep`), has nonempty interior.

Proof: `π` is unitarizable (`isUnitarizable_of_isSquareIntegrableModCentralSubgroup`; the Haar
measure on the quotient by the split centre is inversion invariant) and admissible. Its smooth
dual is admissible (`SmoothRep.isAdmissible_contragredient_iff`) and unitarizable, because a
unitary structure on an admissible representation identifies it with the conjugate of its
smooth dual (`smoothDualEquiv`, `isUnitarizable_iff_of_conjugateEquiv`). Both properties pass to
the conjugates along the identification of the Levi of `θ_s` with `M_I(F)`
(`thetaLeviConjugation`). The Iwasawa decompositions `G(F) = (s·P)(F) K`
(`theta_parabolic_mul_compact`) and `G(F) = P(ψ₊)(F) K`
(`isIwasawaPair_dynamicParabolic_of_minimal`) hold. So `chainDomainInteriorNonempty` applies.
