# The prescribed central character in the finite-place trace tests

`kpFixedCentreRestriction` restricts a character `Ω` of the full adelic covered
centre to the centre of the twisted finite-place cover. It uses exactly the
embedding `kpFinitePlaceTwistedAdelicEmbedding` from
[`KPGlobalLiftStatement`](KPGlobalLiftStatement.md). This construction relates
three Library conditions used in the fixed-character comparison of Flicker and
Kazhdan, *Metaplectic correspondence* (1986), pp. 53–54, §§8, 18 and 20.

* `HasKPCentralAction.finite_scalar` gives the scalar action of this restriction
  on any irreducible `τ` satisfying `IsKPL2RightTranslationIsotypic` for a subspace
  with adelic action `Ω`. It applies separately to the lift and to each competitor
  in [`KPFixedCentreGlobalLiftStatement`](KPFixedCentreGlobalLiftStatement.md).
* `IsKPCompatibleCentralCharacter.finite_coefficient` and `finite_power` give
  genuineness for the transported coefficient character and the value on the
  normalized section at `aⁿ I`. The latter equals the ordinary character `ω`
  evaluated on the class of the idele supported at the place with entry `a`.
* `IsKPCompatibleCentralCharacter.finite_matching` applies the matching hypothesis
  `AreKPCentralAverageMatching` from
  [`KPTraceComparisonStatement`](KPTraceComparisonStatement.md) to this same
  restricted character. It assumes the ordinary character in the matching test
  agrees pointwise with the indicated restriction of `ω`. For every `x` whose
  `n`-th power is regular semisimple it obtains `KPHeckeIntegralIdentity` for
  the two central averages at `x` and its twisted star image.

## Proof and scope

`finiteIdeleInclusion_of_completion_equiv` identifies the idele in the local
scalar formula with the usual finite idele of the transported unit. The inverse
completion comparison is continuous and agrees with the canonical comparison
on the dense number field, hence agrees everywhere.

Split an adelic element into a factor commuting with the whole local image and
a factor in that image. Both commute with the image of a central local element.
Transport this observation through the two cover isomorphisms to define the
restriction. The coefficient identity follows by tracing the inclusion of roots
of unity through these maps. The local scalar formula is the finite-place clause
of the adelic compatibility condition. These are precisely the two tests on
covered characters quantified over by the matching condition.

For the action statement, the isotypy hypothesis provides a nonzero intertwiner
into the subspace. It is injective by irreducibility. Evaluating at a central
element and using the adelic action on the image gives the scalar formula on
`τ`. The density clause of isotypy is unnecessary for this implication.

This argument concerns the local tests and local actions. It gives no global
spectral expansion. In particular it does not place the family quantified over
in `KPTraceComparisonStatement` in the prescribed sector or show that the family
accounts for every competitor with the required multiplicities.
