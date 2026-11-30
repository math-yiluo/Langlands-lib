# Twist transport of the opposite canonical scalar

Lean module: `Langlands.Representation.Plancherel.DynamicOppositeScalarTwist`, namespace
`Langlands.Plancherel.DynamicOppositeScalarTwist`.

Let `χ : 𝔾ₘ ⟶ G` be a cocharacter of a group scheme over a nonarchimedean local field `F`, with
dynamic parabolic, opposite parabolic and Levi `levi χ`
(`Langlands.Representation.Plancherel.DynamicOppositeStandardIntertwining`), and `K` a compact
open subgroup. For a smooth representation `A` of `levi χ` the Library defines the forward and
reverse full convergence regions `forwardFullDomainRegion χ K hK A`,
`reverseFullDomainRegion χ K hK A` of the standard intertwining integrals in the unramified
parameter, and, from analytic continuations of the two intertwining families, the canonical
rational scalar `conditionalCanonicalRationalScalar` (`DynamicOppositeCanonicalScalar`), the
function `z ↦ j(A ⊗ z)` of Waldspurger (2003), IV.3, as an element of the rational function
field of the unramified parameter.

The module proves that this scalar is compatible with twisting the representation by an
unramified character `τ` of the parameter. `B` is a smooth representation of `levi χ` with an
equivalence `a` between `A ⊗ τ` (twist by the transported character `parameterTransport χ τ`)
and `B`.

- `forwardFullDomainRegion_twist_iff`, `reverseFullDomainRegion_twist_iff`:
  `τ z` lies in the forward (reverse) full region of `A` if and only if `z` lies in that of `B`.
  Both are instances of `standardIntertwiningFullDomainRegion_translation_iff`.
- `conditionalCanonicalRationalScalar_twist`: the canonical scalar of `B` is the translate by
  `τ` of the canonical scalar of `A`,
  `j_B = rationalUnramifiedFunctionFieldTranslation … τ j_A`, that is `j(B ⊗ z) = j(A ⊗ τ z)`.
  The two sides may use independent continuation data, convergence sets and irreducibility
  loci; generic irreducibility is needed on an open set for `A` and on a nonempty set for `B`.

## Proof

The canonical scalar is the scalar extracted from the composite of the two continued induction
intertwiners (`standardInductionCompositeCanonicalRationalScalar`). By the two region lemmas,
the forward and reverse convergence sets of `B` lie in the preimages of the corresponding full
regions of `A` under `z ↦ τ z`. The Library's
`continuedInductionCompositeRationalScalar_base_independent`
(`ContinuedIntertwiningScalarBaseChange`) says that this extracted scalar changes by the
translation by `τ` when the base representation is replaced by an equivalent twist. Its
remaining hypothesis is the naturality of the intertwining integrals under the equivalence `a`
on the convergence sets of `B`, which is `standardInductionIntertwinerFamily_natural` for the
forward and for the reverse family. The two scalars are extracted at points of the
irreducibility loci (`compactInductionScalarExtraction`).

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333. The scalar is the function `j` of
IV.3 read on the unramified parameter. The twist identity expresses that `j` is a function on the
orbit, so that the parametrizations of one orbit from two base points differ by a translation;
it enters the twist invariance of the Plancherel density in Remarque VIII.2.2.
