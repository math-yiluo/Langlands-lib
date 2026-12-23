# Lifted Picard charts for groups of arbitrary order

Let \(X\) be a smooth proper geometrically connected curve over an
algebraically closed field \(k\). Let \(p:Z\to X\) be finite, flat,
surjective and locally of finite presentation, with \(Z\) an integral
smooth proper curve over \(k\). These cover conditions are grouped in
`ComponentDeck.CurveProperties`. A finite group \(G\) acts over \(X\).
On a nonempty open \(O\) the cover is étale
and the action on each geometric fibre is simply transitive.

Use a basis of a finite free integral \(G\)-module to form a power \(K\)
of the smooth affine restriction of units \(J\) along \(p\), with
geometrically connected fibres. The action on \(K\) combines the deck
action and the action on the lattice. Let \(W=K^G\) denote the product
indexed by the elements of \(G\), and write \(F\) for the fixed subgroup
of \(K\). Given the two maps of `PowerCoordinates.NeutralNorm`,
`InducedReductionAtlasArbitraryOrderStatement` asserts the existence of a `ReductionAtlas`
for each of them.

* The norm maps \(K\) to the identity component of \(F\).
* The sum of the differences maps \(W\) to the identity component of
  the kernel of the norm to \(F\).

Each conclusion supplies a locally finite type smooth chart of the target
torsor classes carrying a family of target torsors and a family of source
torsors mapping equivariantly to it. The two charts may be different.
The maps and their smooth quotient properties are inputs to the statement.
The formulation in [InducedReductionAtlas](InducedReductionAtlas.md) assumes
that the order of \(G\) is invertible in \(k\). Here the order is arbitrary.

This is a derived geometric step in the norm approach to the coinvariants
calculation of Ngô Bảo Châu,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Proposition 4.10.3 (printed p. 72), used for the marked maps in
Proposition 5.5.1 (p. 98). On the marked component of the normalized
split cover, the two charts are the inputs `Aq` and `Ap` of
`SplitComponent.exists_of_neutralNorm`. An outer frame can contribute
to the stabilizer of the component even though a nonidentity outer
translation cannot fix a geometric point of the cover.
