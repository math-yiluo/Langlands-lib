# The unramified line is geometrically trivial

The module `Langlands.Correspondence.Laumon.UnramifiedLineGeometricTrivialProof` proves
`UnramifiedLineGeometricTrivialStatement`
(`Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement`) as
`unramifiedLineGeometricTrivial`, at the universe of the finite field: for every finite field
`k`, prime `ℓ`, unramified character `χ`, separably closed field `Ω` and `φ : k →+* Ω`, the
derived pullback of `unramifiedLineComplex ℓ χ` along `Spec Ω ⟶ Spec k` is isomorphic to the
unit.

## Proof

`unramifiedLineComplex ℓ χ` is the complex in degree `0` of the lisse sheaf
`unramifiedLine k ℓ χ` on `Spec k`. The first conjunct of `unramifiedLineMonodromy`
(`Langlands.Correspondence.Laumon.UnramifiedLinesProof`) is `IsUnramifiedLineFor`, whose first
part states that the stalk of this sheaf at the geometric point
`fieldGeometricPoint k (AlgebraicClosure k)` has dimension `1`. A finite field is perfect,
so `nonempty_leftDerivedUpperStar_lisseComplex_iso_tensorUnit`
(`Langlands.Correspondence.Laumon.LisseLineSepClosedPoint`) applies: `Spec φ` factors through
that geometric point, where the pullback of the line is the unit sheaf `ℚ̄_ℓ`, and the derived
pullback of its complex is the unit.

This is Laumon (1987), (2.1.2) and Remarque (2.1.2.1), printed p. 152, for the line of `χ`: a
lisse `ℚ̄_ℓ`-sheaf on a field is the Galois module of its fibre at a geometric point, and it
becomes constant over a separably closed field.
