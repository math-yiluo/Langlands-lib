# Generator independence of local σ-lifts

`Langlands.BaseChange.sigmaLiftGeneratorIndependence` proves
`SigmaLiftGeneratorIndependenceStatement` with all four universe parameters free.
For an irreducible admissible essentially square-integrable lower representation
and an irreducible admissible upper representation, a lift identity for `σ`
gives an intertwiner and a trace constant for the same representations and any
second cyclic generator `σ'`. [Statement](SigmaLiftGeneratorIndependenceStatement.md)

In rank at least two, `cyclicGlobalizationWithSplitPlacesTC` realizes the local
extension in one totally complex number-field extension. A coprime power of
the global generator realizes `σ'` and reindexes the coordinates at the split places. After a
determinant twist makes the lower representation square-integrable,
`generalLinearDiscreteSeriesGlobalizationOfTwisted` supplies a single cuspidal
lower presentation up to unramified twist. This theorem uses twisted
globalization for the identity field extension.

The proof applies `cuspidalCyclicBaseChangeLiftAnyDegree` to this lower
presentation with each generator. Arithmetic weak base change gives the same
upper Euler polynomials outside a finite set. The Euler recovery clause
`cuspidalSpectralRigidityTC.2.2` identifies the two upper cuspidal classes.
Transport at the distinguished place gives both local lift identities on
the common upper component. The theorem `sigmaLiftUniqueness` identifies the
given lift, after twisting, with this component for the first generator.
Transport along that equivalence and cancellation of the determinant and
norm twists carry the second identity to the original representations.

The reduction treats rank zero by triviality of the group and rank one by
Hilbert 90, which identifies the two coboundary images and gives equality of
the corresponding orbital integrals. [Reduction](SigmaLiftGeneratorIndependenceReduction.md)

The common-globalization argument follows Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter I,
Theorem 6.2(c), printed p. 51, and its proof on printed p. 57.
Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle* (2011), II.4.6(3) and II.4.7, printed pp. 88–89,
give the generator comparison and the passage to essentially discrete series.
Their global comparison in II.6.18, printed pp. 132–133, uses partial
Rankin–Selberg factors. In Lean this comparison is expressed through
recovery from the cofinite Euler polynomials over the totally complex
upper field.
