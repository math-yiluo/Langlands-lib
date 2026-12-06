# A `κ`-stable constituent of multiplicity one

`Langlands.BaseChange.inducedKappaStableMultiplicityOne` proves
`Langlands.BaseChange.InducedKappaStableMultiplicityOneStatement.{u, uV}` for
nonarchimedean local fields of any characteristic. It produces an irreducible
smooth representation with a `κ`-intertwiner whose composition multiplicity in
the normalized product is one for every finite-length witness of that product.
[Statement](InducedKappaStableMultiplicityOneStatement.md)

The Lean proof applies `inducedKappaStableMultiplicityOneFromHighestDerivativeIrreducibility`
to `Langlands.AllFieldBZ.Derivative.generalLinearHighestDerivativeIrreducibility`
for each local-field package and its topological data. The latter establishes
the irreducibility assertion of Zelevinsky (1980), Theorem 8.1.
[Highest-derivative proof](../AllFieldBZ/Representation/Derivative/GeneralLinearHighestDerivativeIrreducibilityProof.md)

The reduction uses the highest-derivative argument of Zelevinsky (1980),
Proposition 8.4. The iterated functor detects a multiplicity-one constituent and
commutes with twisting, with trivial determinant twist on the rank-zero target.
The bijective `κ`-intertwiner induced from the block intertwiners supplies the
twist equivalence of the product. The reduction transfers that equivalence to
the detected constituent and obtains its composition multiplicity from
Jordan–Hölder uniqueness. [Reduction](InducedKappaStableMultiplicityOneReduction.md)
