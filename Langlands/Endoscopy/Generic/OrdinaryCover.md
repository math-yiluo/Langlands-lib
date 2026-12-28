# A common measure space for ordinary transfer

`OrdinaryCoverStatement` derives the atlas used by `OrdinaryAssemblyStatement`
in the Lie algebra transfer argument for AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix D.3.
It is a geometric reduction using the rational torus diagrams, finite
Cartan families and a section of stable conjugacy.

Work over a nonarchimedean local field of characteristic zero with an
algebraic closure. Take an ordinary context \(C\) for \(G,S,H\), ordinary
data \(D\), kernels \(P,R,Q\) for a common additive character and Cartan
representatives \(L,E\) on \(G,H\). Assume that \(C\) carries roots, that
`OrdinaryGeometry C D` holds, that the kernels satisfy `C.Compatible P R Q`,
and that `OrdinaryComparison K D P Q` holds. Two further inputs are used.

* On each target Cartan the points in the row locus form an open set of
  full measure for the given Cartan measure.
* `GraphWeights D P Q L E` holds. For each measure-preserving linear
  equivalence \(e\) between a source and a target Cartan and each open
  domain \(U\) on which \(ev\) belongs to the row locus and matches \(v\),
  the factor \(\Delta(ev,v)\) is bounded there and its extension by zero
  from \(U\) is measurable.

There is a common topological measure space with measurable open sets, a
family of ordinary rows with continuously varying target point, and two
finite families of measured Cartan branches satisfying `OrdinaryAtlas`.
The target branches have open regions and continuous parameter maps on
those regions. In particular each stable class in any reverse fibre
occurs exactly once over the given regular source point.
