# The density transport of Remarque VII.2.4 from IV.3 (1) and the special splitting

The main theorem of this module is
`Langlands.HarishChandraSchwartz.rationalSourceDensityTransport_of_commonLevi`.
It derives the published proposition
`RationalSourceDensityTransportStatement` (module
`RationalSourceAssociationTransport`) from two propositions that the Library
states:

- `Langlands.Plancherel.ConditionalDynamicCommonLeviScalarAdmissibleStatement`
  (module `DynamicCommonLeviScalarAdmissible`). This is Waldspurger's IV.3 (1)
  for an inducing representation that is admissible and of finite length. For
  two cocharacters `χ, ψ` with the same Levi `M` and a compact `K` that splits
  along their four pairs, the canonical scalar of `ψ` is the transport of the
  canonical scalar of `χ` along the identification of the two parameter
  groups.
- `Langlands.Plancherel.StandardIntertwining.CommonLeviSplitting.SpecialCompactSplitsAlongStatement`
  (module `SpecialCompactCommonLeviSplitting`). A compact with Weyl
  representatives and the parabolic factorizations of a generic cocharacter
  splits along `P(ξ)` and `P(ξ')` whenever the pairings of `ξ` and `ξ'` vanish
  at the same relative roots.

The module `RationalSourceDensityTransportProof` applies the theorem to
`Langlands.Plancherel.conditionalDynamicCommonLeviScalarAdmissible`
(module `DynamicCommonLeviScalarAdmissibleProof`) and
`Langlands.Plancherel.StandardIntertwining.CommonLeviSplitting.specialCompactSplitsAlong`
(module `SpecialCompactCommonLeviSplittingProof`).

The conclusion is `μ(sω) = μ(ω)` for `s ∈ W^G`: J.-L. Waldspurger,
*La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, Lemme V.2.1,
printed pp. 292–293 (PDF page = printed page − 234), registered as
`waldspurger-2003-plancherel`. Remarque VII.2.4, printed p. 320, uses this
equality. The Library statement takes a special-vertex compact `K`, Levi
quotient Haar measures normalized by `K`, and compact pictures and packet
data `Q` using `K`. For every Weyl section comparison datum `C`, every
`n : C.Lift t q` and every orbit point `x` of `t`,
`GlobalForm.componentDensity` at `orbitPointComparison t C q n x` in the
target orbit `C.target t q n` equals the density at `x` in the source orbit.

## Route

By V.2, printed p. 292, the density at a point `ω` of an orbit is
`μ(ω) = j(ω)⁻¹ ∏_α γ(M_α|M)²`. In the Library this is
`SourceForm.orbitDensity`: the unitary value of `plancherelDensity`, which is
the constant `plancherelDensityConstant` times `j_P⁻¹`. Here `j_P` is the
canonical scalar `conditionalCanonicalRationalScalar` of the presentation's
cocharacter at the compact of the packet data. Waldspurger proves Lemme V.2.1
from IV.3 (2), (3), (5) and (6). The Lean proof uses the following identities
for the two factors.

- the scalar `j`, by conjugation along the lift `n` (IV.3 (3), proved as
  `conditionalDynamicOppositeConjugationScalar` in
  `DynamicOppositeConjugationScalarProof`), followed by the change from the
  conjugated cocharacter to the target presentation's cocharacter, which has
  the same Levi (IV.3 (1)).
- the constant `∏_α γ(M_α|M)²`, by invariance under conjugation by a point of
  `K` and by its independence of the parabolic for a fixed Levi.

## Contents

### Values of transported rational functions (`Langlands.Plancherel`)

- `RationalFunctionUnitaryRegular.functionFieldEquiv`: transport along a
  group-scheme isomorphism `e : H ≅ G` preserves regularity at the unitary
  characters.
- `rationalUnitaryValue_functionFieldEquiv_one`: the transported function has
  the same value at the trivial unitary character. The proof writes the
  function as a quotient of regular functions and evaluates both sides.

### Scalar data (`Langlands.Plancherel.OppositeScalarData`)

For the cocharacter `χ`, compact `K`, its two factorizations and inducing
representation `A`, `OppositeScalarData χ … K … A` stores the forward and
reverse whole-operator continuations, nonempty open convergence sets inside
the full-domain regions, and a nonempty open set of unramified characters at
which the induced representations are irreducible. `OppositeScalarData.scalar`
applies `conditionalCanonicalRationalScalar` to these data.

- `OppositeScalarData.nonempty`: an irreducible `A` that is square integrable
  modulo a central subgroup has such data. The continuations and convergence
  sets come from `actualOppositeFullDomainContinuation_of_isHaarMeasure`, and
  the irreducibility locus from
  `DynamicCommonLeviIrreducibility.hasOpenIrreducibilityLocus`.
- `OppositeScalarData.nonempty_pullback`: the same for the pullback of such a
  representation along a topological group isomorphism onto `M(F)`.
- `OppositeScalarData.admissible_finiteLength_pullback`: such a pullback is
  admissible and of finite length.

### Conjugation followed by a change of parabolic

`rationalUnitaryValue_conjugate_change` assumes
`ConditionalDynamicCommonLeviScalarAdmissibleStatement`. Let `g ∈ K₁` and let
`ψ` have the Levi of `gχg⁻¹`. Assume `K₁` has the common-Levi splitting for
`gχg⁻¹` and `ψ`, and let `K₂ = K₁` carry the factorizations for `ψ`. Let
`B = X ∘ e` be irreducible and square integrable modulo a central subgroup.
Then `j⁻¹` of the representation `changeRepresentation (gB)` of
`Z_G(ψ)(F)` is regular at the unitary characters whenever `j(B)⁻¹` is.
Their values at the trivial character agree.

The proof transports the canonical scalar by conjugation using
`conditionalDynamicOppositeConjugationScalar_of_eq` and then applies IV.3 (1)
to `gB`, which is admissible and of finite length. Transport preserves
inversion and regularity, and `rationalUnitaryValue_functionFieldEquiv_one`
identifies the values at the trivial character.

### The density at an orbit representative (`…RationalSemistandard.SourceForm`)

`orbitDensity_representative` applies to an inducing representative `A` in
the unitary orbit of `π`, a representation `B` of the dynamic Levi equivalent
to the pullback of `A`, and scalar data for `B` at the compact of the packet
data `q`. Then `j_P(B)⁻¹` is regular on the unitary characters, and the
density at the class of `A` is
`plancherelDensityConstant · j_P(B)⁻¹(1)`. The proof writes the class of `A`
as a unitary twist of `π`. The twist lemmas `plancherelWeight_twist`
(`PlancherelWeightSymmetry`) and
`DynamicOppositeScalarTwist.conditionalCanonicalRationalScalar_twist` then
move the evaluation point of the packet data to the trivial character of `B`.

### A compact Weyl lift and a second cocharacter (`…RationalSemistandard.SourceConstants`)

These lemmas take a normalizing point `n` of the maximal split torus and
cocharacters `ζ, ζ₂` with `Z_G(ζ₂) = n Z_G(ζ) n⁻¹`.

- `pairing_zero_iff_of_conjugate_centralizer`: the pairings of `n · ζ` and of
  `ζ₂` vanish at the same relative roots. This uses
  `groupHom_cocharacterAut_comp` and
  `root_zero_imp_of_dynamicCentralizer_rationalPoints_le` in both directions.
- `isCommonLeviSplitting_of_conjugate_centralizer`: assume
  `SpecialCompactSplitsAlongStatement`, and let a compact `K` have Weyl
  representatives and the parabolic factorizations of a generic cocharacter.
  Then `K` has the common-Levi splitting for `nζn⁻¹` and `ζ₂`. The opposite
  pairs come from the negated cocharacters by
  `groupHom_neg_comp_eq_oppositeCocharacter`.
- `plancherelDensityConstant_congr` gives equality of the constants for equal
  compacts at a fixed cocharacter.
- `plancherelDensityConstant_eq_of_conjugate_centralizer`: for `n ∈ K` and
  such a `K`, the constants of `ζ` and `ζ₂` at `K` agree. The proof unfolds
  the constant to `rankOneGammaProduct`. It uses the common-Levi independence
  `RationalDynamicSource.rankOneGammaProduct_eq_of_pairing_zero_iff`
  (`RationalPlancherelConstantCommonLevi`), with the limit stability of `K`
  obtained from `mul_mem_iff_of_weylRepresentatives` and
  `compact_split_iff_limit_stable`. It also uses
  `rankOneGammaProduct_eq_of_normalizer_mem_compact`
  (`RationalSemistandardWeylSource`).

### The main theorem

The proof of `rationalSourceDensityTransport_of_commonLevi` proceeds in
seven steps.

1. Every orbit point is the class of an inducing representative `A`
   (`GlobalSynthesis.componentOrbitPoint_surjective`).
   `orbitPointComparison_representative` sends it to the class of
   `C.representative t q n A`, the pullback of `A` along inverse conjugation
   by `g = n`.
2. The special-vertex compact gives `SpecialCompactProperties`, hence Weyl
   representatives and parabolic factorizations of `K`. The lift satisfies
   `g ∈ K`. By `WeylOrbits.conjugateAnchor_eq`, the target presentation's
   cocharacter has the centralizer of `g χ_t g⁻¹`.
3. Scalar data `Pt` for the pullback of `A` to the dynamic Levi of `χ_t`
   come from `OppositeScalarData.nonempty_pullback`. Scalar data `Pq` for
   `changeRepresentation (g · pullback A)` on the target Levi come from the
   same lemma.
4. The pullback of the target representative is equivalent to that
   representation by the identity of the space. On points of the Levi both
   are `h ↦ A(g⁻¹ h g)`.
5. `orbitDensity_representative` at both indices writes the two densities as
   constant times the value of `j⁻¹` at the trivial character.
6. `rationalUnitaryValue_conjugate_change` identifies the two values.
7. `plancherelDensityConstant_eq_of_conjugate_centralizer`, transported
   along `(Q ·).compact = K`, identifies the two constants.
