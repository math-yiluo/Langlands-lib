# Proof of IV.3 (1) for admissible inducing representations of finite length

Lean module: `Langlands.Representation.Plancherel.DynamicCommonLeviScalarAdmissibleProof`.

The theorem `Langlands.Plancherel.conditionalDynamicCommonLeviScalarAdmissible` proves exactly
`Langlands.Plancherel.ConditionalDynamicCommonLeviScalarAdmissibleStatement` (module
`DynamicCommonLeviScalarAdmissible`, see [the statement and its source notes](DynamicCommonLeviScalarAdmissible.md)),
with universe parameters `u` (the field) and `uV` (the inducing representation). The module
contains no `sorry`; its declarations use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered as
`waldspurger-2003-plancherel` (PDF page = printed page − 234).

- IV.3 (1), printed pp.285–286 / PDF pp.51–52: `j_P` does not depend on `P ∈ P(M)`. The
  proof composes standard intertwining operators of parabolic subgroups with Levi `M` by
  IV.1 (12) and cancels `J_{P'|P}`.
- IV.1 (12), printed p.283 / PDF p.49: if `d(P'', P) = d(P'', P') + d(P', P)` then
  `J_{P''|P}(π) = J_{P''|P'}(π) J_{P'|P}(π)`.
- Théorème IV.1.1, printed p.278 / PDF p.44: for `π` admissible of finite length the
  integrals converge on a translated cone and are rational in the unramified parameter.

The proof below follows this route. For two parabolics `P = P_G(χ)` and `P' = P_G(ψ)` with
Levi `M = Z_G(χ)(F) = Z_G(ψ)(F)` and their opposites `P̄ = P_G(χ⁻¹)` and `P̄' = P_G(ψ⁻¹)`, the
Library's comparison theorem
`standardInductionCompositeCanonicalRationalScalar_eq_of_parabolicComposition` (module
`StandardInductionCanonicalScalarComposition`) concludes that the two canonical scalars are
equal from eight composition identities on nonempty open sets of parameters. This module
establishes these eight identities, with continuations of the eight cross integrals, for an
admissible representation `A` of `M` of finite length. The new analytic input is the triple
convergence domain of the module `DynamicCommonLeviTripleDomain`. The auxiliary declarations of
this module are derived from the Library's constructions. They are not further results taken
from the source.

## Auxiliary results

### Triples with opposite endpoints (section `Triple`)

**`isDistanceAdditive_of_inverse`.** If `ψ₂ = ψ₀⁻¹`, then `IsDistanceAdditive ψ₀ ψ₁ ψ₂` holds for
every `ψ₁`. This is the group form `U₀ ∩ U₂ ≤ U₁`, `Ū₀ ∩ Ū₂ ≤ Ū₁` of
`d(P₂, P₀) = d(P₂, P₁) + d(P₁, P₀)` (module `DynamicCommonLeviComposition`). Both intersections
are trivial by `radical_inf_oppositeRadical` (module `DynamicOppositeStandardIntertwining`).

**`hasOpenInductionComposition_of_triple`.** Let `ψ₀, ψ₁, ψ₂` have centralizer `Z_G(χ)`, let
`ψ₂ = ψ₀⁻¹`, let `K` split along the pairs `(ψ₀, ψ₁)` and `(ψ₁, ψ₂)`
(`CommonLeviSplitting.SplitsAlong`), and let the three squared-modulus identities hold. Let
`Ω₁₀`, `Ω₂₁` lie in the full domains of the integrals `J_{P₁|P₀}`, `J_{P₂|P₁}`. Let `D` be an open
nonempty set inside `Ω₁₀`, `Ω₂₁` and the full domain of `J_{P₂|P₀}`. Then the restricted families
`pairFamily` satisfy `HasOpenInductionComposition` on `D`, that is
`J_{P₂|P₀} = J_{P₂|P₁} ∘ J_{P₁|P₀}` there. Pointwise this is IV.1 (12) on the full domain,
`conditionalDynamicCommonLeviComposition` (module `DynamicCommonLeviCompositionProof`), applied
with the factorization `distanceAdditiveRadicalFactorization` (module
`DynamicCommonLeviFactorizationProof`) and `isDistanceAdditive_of_inverse`.

### Continuation data along a parameter isomorphism (section `InverseTransport`)

Let `iso : L ≅ L'` be an isomorphism of parameter group schemes. Let `e : L(F) ≃ M` and
`e' : L'(F) ≃ M` be identifications with `e' ∘ iso = e` on rational points. Write
`R(z) = z ∘ iso⁻¹` (`rationalUnramifiedCharacterTransport iso`).

- `transport_preimage_nonempty`: preimages of nonempty sets under `R` are nonempty.
- `transport_mem_fullDomainRegion`, `transport_preimage_subset`: `R` maps the full domain of a
  standard integral computed through `e` into the one computed through `e'`, and preimages of
  subsets of the latter lie in the former. Both follow from
  `standardIntertwiningFullDomainRegion_restrict_iff` (module `DynamicOppositePairScalarProof`)
  and `rationalUnramifiedCharacterRestrict_transport` (module `DynamicOppositeConjugationScalar`).
- `transport_isIrreducible`: irreducibility loci of the normalized inductions pull back along
  `R`, by `unramifiedLeviInduction_congr` and `unramifiedCharactersHomeomorph_restrict`.
- `compactStandardFamily_congr`: the compact picture of the standard integral at a point of
  its full domain depends only on the parameter.
- `inverseTransportContinuation`: continuation data of the compact standard integrals computed
  through `e'` give continuation data of those computed through `e`. It is
  `continuationRestrict iso.inv` (module `DynamicOppositePairScalarProof`), which precomposes the
  denominator and numerators with `R`. The operator identity is
  `standardInductionIntertwinerFamily_compact_restrict`.

## Proof of the main theorem (section `Dynamic`)

### Reduction to one Levi subgroup

The private theorem `scalarAdmissible_transport` states the comparison with the data of the
pair `(P(ψ), P(ψ⁻¹))` over an arbitrary parameter group scheme `L'` with an isomorphism
`iso` from `parameterScheme χ`, over an arbitrary subgroup `M'` with `M' = levi χ`, an
identification `e' : L'(F) ≃ M'`, a topological group isomorphism `f : levi χ ≃ M'` that is the
identity on underlying points, and `A' = A ∘ f⁻¹`. Using a generic `L'` gives the
rational points of `L'` the single point topology `pairScalarPointTopology`, the same device as
`pairScalar_transport` in the module `DynamicOppositePairScalarProof`. The main theorem
instantiates `L' = parameterScheme ψ`, `iso = parameterChangeIso χ ψ hM`,
`e' = parameterHomeomorph ψ`, `f = leviChange χ ψ hM` (identity on points by
`leviChange_apply_coe`), the compatibility `parameterHomeomorph_parameterChangeIso`,
`A' = changeRepresentation χ ψ hM A`, and `levi ψ = levi χ` from `changeLevi_mem_iff` (all in
the module `DynamicOppositePairScalar`). After substituting `M' = levi χ`, `f` is the identity
by extensionality and `A' = A` by `pairScalar_pullback_refl`.

Write `P₀ = P(χ)`, `P₁ = P(ψ)`, `P₂ = P(ψ⁻¹)`, `P₃ = P(χ⁻¹)`; they play the roles of `P`, `P'`,
`P̄'`, `P̄`. All eight cross integrals below are computed by `pairFamily` on the parameters of
`χ`, with the common decompositions `commonDecomposition` of `levi χ` (module
`DynamicCommonLeviComposition`). `Z_G(χ⁻¹) = Z_G(χ)` and `Z_G(ψ⁻¹) = Z_G(χ)` are
`Dynamic.centralizer_inverseCocharacter` and `centralizer_inverseCocharacter_eq`.

### Squared moduli of the cross integrals

For each of the eight ordered pairs `(P₀,P₁)`, `(P₂,P₀)`, `(P₃,P₂)`, `(P₁,P₃)`, `(P₁,P₀)`,
`(P₃,P₁)`, `(P₂,P₃)`, `(P₀,P₂)`, the first component of
`conditionalDynamicCommonLeviContinuation` (module `DynamicCommonLeviContinuationProof`,
Théorème IV.1.1) gives the `SquaredModulusCompatibility` identity. It uses `hadm`, `hfin` and
the factorizations `G(F) = Pᵢ K`; for `P₂` and `P₃` these are the hypotheses on the opposite
parabolics.

### Eight triple domains

`ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion` (module
`DynamicCommonLeviTripleDomain`) gives for each triple `(Q, R, Q⁻¹)` a nonempty open set inside
the three full domains of `J_{R|Q}`, `J_{Q⁻¹|R}` and `J_{Q⁻¹|Q}`. It is applied to the eight
triples of the eight identities:

| set | triple `(Q, R, Q⁻¹)` | identity |
| --- | --- | --- |
| `D₁` | `(P₂, P₀, P₁)` | `J_{P₁\|P₂} = J_{P₁\|P₀} J_{P₀\|P₂}` |
| `D₂` | `(P₁, P₃, P₂)` | `J_{P₂\|P₁} = J_{P₂\|P₃} J_{P₃\|P₁}` |
| `D₃` | `(P₃, P₂, P₀)` | `J_{P₀\|P₃} = J_{P₀\|P₂} J_{P₂\|P₃}` |
| `D₄` | `(P₀, P₁, P₃)` | `J_{P₃\|P₀} = J_{P₃\|P₁} J_{P₁\|P₀}` |
| `D₅` | `(P₃, P₁, P₀)` | `J_{P₀\|P₃} = J_{P₀\|P₁} J_{P₁\|P₃}` |
| `D₆` | `(P₀, P₂, P₃)` | `J_{P₃\|P₀} = J_{P₃\|P₂} J_{P₂\|P₀}` |
| `D₇` | `(P₂, P₃, P₁)` | `J_{P₁\|P₂} = J_{P₁\|P₃} J_{P₃\|P₂}` |
| `D₈` | `(P₁, P₀, P₂)` | `J_{P₂\|P₁} = J_{P₂\|P₀} J_{P₀\|P₁}` |

The rows are the hypotheses `h₁₂`, `h₂₁`, `h₀₃`, `h₃₀`, `h₀₃'`, `h₃₀'`, `h₁₂'`, `h₂₁'` of the
comparison theorem. When the opposite of `Q` is written `Q⁻¹ = P₁` or `P₀` (rows 1, 3, 5, 7),
the identification `(ψ⁻¹)⁻¹ = ψ` is `Dynamic.inverseCocharacter_inverseCocharacter`.

### Continuations of the cross integrals

Each cross integral occurs in two rows of the table. Its region is the union of the two sets of
these rows: `Ω₁₀ = D₁ ∪ D₄`, `Ω₀₂ = D₁ ∪ D₃`, `Ω₂₃ = D₂ ∪ D₃`, `Ω₃₁ = D₂ ∪ D₄`,
`Ω₀₁ = D₅ ∪ D₈`, `Ω₁₃ = D₅ ∪ D₇`, `Ω₃₂ = D₆ ∪ D₇`, `Ω₂₀ = D₆ ∪ D₈` (`Ωᵢⱼ` for the integral from
`Pⱼ` to `Pᵢ`). Each is open, nonempty and inside the full domain of its integral. On it,
`pairCompactRationalOn_of_isOpen_subset` (module `DynamicContinuationOpenFullDomain`) gives a
regular denominator clearing the compact operator, using a split component of
`parameterScheme χ` from `splitComponentStatement`. Then `rationalOperatorContinuation` (module
`RationalUnramifiedOperatorContinuation`) gives the continuation data `PairContinuation`.

### The eight composition identities

Each row is `hasOpenInductionComposition_of_triple` on its set `Dₖ`. The two splittings come
from the four fields `left`, `left_inverse`, `right`, `right_inverse` of the hypothesis
`IsCommonLeviSplitting K χ ψ`, inverted by `SplitsAlong.inverse` where needed. The squared
modulus of `J_{Q⁻¹|Q}` is that of the corresponding standard pair: for `(P₁, P₂)` and
`(P₂, P₁)` the identities `hsq₁₀'`, `hsq₀₁'` of `scalarAdmissible_transport` (in the main theorem
`conditionalSquaredModulus ψ` and `conditionalReverseSquaredModulus ψ`), and for `(P₀, P₃)` and
`(P₃, P₀)` the identities `conditionalSquaredModulus χ` and `conditionalReverseSquaredModulus χ`
(module `DynamicOppositeStandardIntertwining`).

### Transport of the data of `ψ` and conclusion

`inverseTransportContinuation` carries the continuations `p'`, `q'` of the pair
`(P(ψ), P(ψ⁻¹))` to the parameters of `χ`. The preimages under `R` of the convergence sets
`DForward'`, `DReverse'` and of the irreducibility locus `D'` are open (continuity of `R`),
nonempty and inside the right regions, and the induction from `P₁` is irreducible on the
preimage of `D'` (section `InverseTransport`).
`standardInductionCompositeCanonicalRationalScalar_transport` (module
`DynamicOppositePairScalarProof`) states that the canonical scalar of `(P(ψ), P(ψ⁻¹))` is the
image under `rationalUnramifiedFunctionFieldEquiv … iso` of the scalar computed from the
transported data. Finally `standardInductionCompositeCanonicalRationalScalar_eq_of_parabolicComposition`,
with `P₀, P₁, P₂, P₃` as above, the forward and reverse quotient, radical and intersection
measures of `χ` for `(P₀, P₃)` and of `ψ` for `(P₁, P₂)`, the continuations `p`, `q`, the
transported continuations, the eight cross families with their continuations and the eight identities,
identifies the transported scalar with the scalar of `(P(χ), P(χ⁻¹))`.
`conditionalCanonicalRationalScalar χ …` is by definition this scalar.

## Dependencies

Imports: `DynamicCommonLeviScalarAdmissible` (the target), `DynamicCommonLeviTripleDomain`,
`StandardInductionCanonicalScalarComposition`, `DynamicOppositePairScalarProof`,
`DynamicCommonLeviCompositionProof`, `DynamicCommonLeviFactorizationProof`,
`DynamicCommonLeviContinuationProof`, `DynamicContinuationOpenFullDomain` and
`DynamicOppositeConjugationScalar`, all in `Langlands.Representation.Plancherel`.
