# Realizing regular parameters from Blattner models

`RealReductiveGroup.fullSliceRegularParameterExistence_of_blattner` gives the
regular representation input to elliptic Cartan occurrence on a connected
linear real reductive group with `R.zeroGroup = ⊤`. It is a conditional
argument derived from the construction part of WP7A of the real reductive
groups design note. It uses `IntegralBlattnerConstructionStatement` for all
linear groups in the indicated universes, and the cover, model descent,
strict coinvariant and Cartan trace statements for `R`. It also assumes
`HarishChandraRegularCharacterStatement`. No exhaustion or equivalence
classification of discrete series is used.

For a compact Cartan and regular Harish-Chandra parameter, the integral
cover gives a lifted parameter with analytically integral half sum. Apply
the construction there and descend the resulting model by
`BlattnerModelDescentStatement`. This is the argument of
`exists_blattnerModel_of_integralCover`.

Two algebraic comparisons carry the model data through globalization.

* `GKModule.HasStrictCoinvariants.of_surjective` pulls a nonzero eigenfunctional
  back by a surjective Lie intertwiner. The pullback annihilates the span
  of the nilradical action and has the same split eigenvalue, so the strict
  chamber inequality follows from that on the source.
* `compactCartanHighestWeightSpaceEquiv` restricts an intertwining linear
  equivalence to the weight vectors killed by the specified root spaces.
  The weight and vanishing equations are preserved in both directions.
  Thus `HasBlattnerSpectrum.of_equiv` preserves finite dimensionality,
  vanishing and multiplicity, with the same Weyl action and signs.

`IsBlattnerModel.exists_discreteSeriesOfParameter` uses the invariant positive
form and admissibility to apply `UnitaryCompletion.exists_isUnitaryGlobalization`.
The resulting Hilbert representation is irreducible by
`IsUnitaryGlobalization.isIrreducible`. The Lie intertwining identity transfers
strict coinvariants to its Harish-Chandra module, so the square-integrability
criterion gives discrete series for the given Haar measure. Since the norm-one
subgroup is the whole group, restriction preserves irreducibility. The regular
character theorem on that subgroup gives a regular character with trivial split
character. The transferred Blattner spectrum and `BlattnerCartanTraceStatement`
then give its compact Cartan formula at the original parameter.
