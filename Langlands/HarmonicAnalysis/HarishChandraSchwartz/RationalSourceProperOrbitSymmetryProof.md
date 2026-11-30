# The orbit comparisons of VIII.2.2 at the source compact

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperOrbitSymmetryProof`.

The module proves `Langlands.HarishChandraSchwartz.RationalSourceProperOrbitSymmetryStatement`
(`RationalSourceSynthesisInputs`) as the theorem
`Langlands.HarishChandraSchwartz.rationalSourceProperOrbitSymmetry`. The statement is the orbit
part of Waldspurger (2003), Remarque VIII.2.2, at the normalization fixed by one special-vertex
compact `K`. For every packet datum `Q t` with `(Q t).compact = K`, it asserts
`GlobalSynthesis.ProperOrbitSymmetryStatement a ha mu d hindex hG rs Q`: on the proper
semistandard components the smooth contragredient, the complex conjugate and every ambient
unitary unramified twist give homeomorphisms of the unitary orbits that preserve the normalized
orbit measure, match representatives with their transforms with equal formal degrees and carry
the density to the density; and the density is real.

The proof constructs each comparison at every semistandard index; properness is not used. Of
the hypotheses of the statement, the proof uses the maximal split torus, the generic cocharacter,
the special-vertex property of `K` and `(Q t).compact = K`. It does not use the compactness
hypothesis on `K`, the Iwasawa pair property, the equalities `(d p).compact = K`, or the
identification of `mu p` with the source quotient Haar measure. The module adds a local instance
`properOrbitLeviLocallyCompact`: `levi p` is locally compact, being closed in `G(F)`.

## Orbit classes under an equivariant permutation

Namespace `Langlands.Plancherel`. For a group `X` acting on `D`, a permutation `Ψ` of `D` with
`Ψ (z • x) = τ z • Ψ x` for a group automorphism `τ` preserves the orbit relation
(`orbitRel_iff_of_equivariant`). `orbitClassEquiv` is the induced permutation of the orbit
classes (`orbitClassEquiv_mk`). `mem_orbit_of_orbitClassEquiv`: if it sends the class of `x` to
the class of `y`, then `Ψ x` lies in the orbit of `y`.

## The orbits and their measures

Namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.GlobalSynthesis`. At an index
`p`, `Orb(p)` is the set of orbit classes of discrete series of `levi p` and `orbitBase p O` is
the class of the chosen representative of `O` (`mk_orbitBase`); the orbit of `O` is the orbit of
`orbitBase p O`.

- `measurePreserving_orbitHomeomorph`: let `Ψ` be a permutation of the discrete-series classes
  equivariant over a bicontinuous automorphism `τ` of the unitary unramified characters, with
  `Ψ (orbitBase p O)` in the orbit of `orbitBase p O'`. If the character measure
  `SourceMeasure.unitaryCharacterHaar` is invariant under `z ↦ τ(z) s` for every `s`, then the
  orbit homeomorphism `discreteSeriesOrbitHomeomorph'` (`DiscreteSeriesOrbitSymmetry`) carries
  `componentOrbitMeasure` at `O` to that at `O'`. The stabilizers are finite
  (`SourceMeasure.finite_literalDiscreteSeriesStabilizer`) of equal cardinality
  (`nat_card_discreteSeriesStabilizer_eq`); the normalized orbit measure is the orbit measure of
  the character measure (`SourceMeasure.normalizedOrbitMeasure_eq`), and
  `measurePreserving_discreteSeriesOrbitTransport` applies.
- `map_inv_mul_unitaryCharacterHaar`, `map_mul_unitaryCharacterHaar`: the character measure is
  invariant under `z ↦ z⁻¹ s` and under `z ↦ z s`. The character group is compact and
  commutative, and the measure is a Haar measure on it, so it is invariant under inversion and
  under translations.

## The smooth contragredient

- `checkClass p` is the contragredient permutation
  `DiscreteSeriesClass.contragredientEquiv` of the classes at `p`; `checkClass_smul` is its
  equivariance over inversion (`DiscreteSeriesClass.contragredient_smul`).
- `checkOrbitEquiv p` is the induced permutation of `Orb(p)`. `checkClass_mem_orbit`: the
  contragredient of `orbitBase p O` lies in the orbit of the image class.
- `checkPointEquiv p O` is the orbit homeomorphism. With `s • orbitBase(O^∨) = (orbitBase O)^∨`
  it sends `orbitBase O ⊗ z` to `orbitBase(O^∨) ⊗ z⁻¹ s` (`checkPointEquiv_orbitMap`).
- `checkRepresentative` sends a representative `A` of the orbit of `O` to its smooth
  contragredient `IrreducibleAdmissibleRep.contragredient`, a representative of the image orbit,
  and `checkPointEquiv_componentOrbitPoint` says the homeomorphism matches them.
  `componentFormalDegree_checkRepresentative` is
  `representationFormalDegree_smoothContragredient`.
- `componentDensity_checkPointEquiv`: the density at the image of `ω` is the density at `ω`.
  Writing `ω = orbitBase O ⊗ z`, this is `SourceForm.orbitDensity_contragredient`
  (`RationalSemistandardOrbitDensitySymmetry`). Its splitting hypotheses on the common compact
  `K` are `specialVertexCompact_parabolic_split` and
  `specialVertexCompact_oppositeParabolic_split`, and its common-compact hypothesis is
  `(Q t).compact = K` at both orbits.
- `checkSymmetry rel hrel` assembles a `ProperOrbitSymmetry` over `checkOrbitEquiv` for any
  relation `rel` that holds between every square-integrable representative and its smooth
  contragredient. The measure part uses `map_inv_mul_unitaryCharacterHaar`.

## The complex conjugate

`nonempty_conjEquiv_contragredient`: the complex conjugate of an irreducible representation of
`levi p` that is square integrable modulo the split centre is equivalent to its smooth
contragredient. Square integrability gives an invariant positive definite form
(`squareIntegrableCentralSubgroupForm`; `levi p` is unimodular by `levi_modularCharacter`), and
`conjEquivSmoothContragredient` applies. Hence the conjugate comparison uses the same
permutation, homeomorphisms and representatives as the contragredient comparison, with this
equivalence as the relation.

## Ambient twists

For a unitary unramified character `χ0` of `G(F)`:

- `twistCharacter χ0 p` is its restriction to `levi p` as a unitary unramified character
  (`SourceForm.ambientCharacterRestrict`); `twistCharacter_toMonoidHom` identifies it with
  `χ0 ∘ (levi p).subtype`, which has open kernel (`twistCharacter_isOpen_ker`).
- `twistClass` is translation by `twistCharacter χ0 p` on the classes, equivariant over the
  identity (`twistClass_smul`), and it preserves each orbit (`twistClass_mem_orbit`).
  `twistPointEquiv` is the resulting homeomorphism of each orbit, `ω ⊗ z ↦ ω ⊗ z χ0|`
  (`twistPointEquiv_orbitMap`).
- `twistRepresentative` twists a representative by `χ0 ∘ (levi p).subtype`
  (`IrreducibleAdmissibleRep.twist`), and `twistPointEquiv_componentOrbitPoint` matches it.
  `componentFormalDegree_twistRepresentative` is `representationFormalDegree_unitaryTwist`.
- `componentDensity_twistPointEquiv` is `SourceForm.orbitDensity_ambient`.
- `twistSymmetry χ0` assembles the `ProperOrbitSymmetry` over the identity permutation, the
  relation being the identity equivalence of the twisted representation; the measure part uses
  `map_mul_unitaryCharacterHaar`.

## Reality of the density and assembly

`properOrbitDensityReal`: by `rationalSemistandardDensitySign` the density at every orbit point
is a nonnegative real number, hence equal to its conjugate.

`properOrbitSymmetry` combines `checkSymmetry` with the relation `A^∨ ≅ B` (taking
`B = A^∨` and the identity equivalence), `checkSymmetry` with the relation `Ā ≅ B` (by
`nonempty_conjEquiv_contragredient`), `twistSymmetry` for every `χ0`, and
`properOrbitDensityReal`. `rationalSourceProperOrbitSymmetry` introduces the data of the
statement and applies `properOrbitSymmetry`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, Remarque VIII.2.2, with the special
maximal compact subgroup and the measure normalizations of I.1.
