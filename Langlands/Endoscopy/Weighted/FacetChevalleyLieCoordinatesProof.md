# The split Moy–Prasad Lie filtration in pinned coordinates

`Langlands.Endoscopy.Weighted.Facet.kpSplitChevalleyLattices` proves
`KPSplitChevalleyLatticesStatement`. Fix the split coordinates \(c\) and
the rational toral position \(v\). Let \(P\) be the base of the building
datum specified by the assignment.

By `maximalSplitTorusConjugacy` there is a rational point \(g\) whose
inner automorphism carries the pinned torus to \(P.S\). On the character
lattice of the pinned torus use the real functional
\[
  w(\chi) = v\bigl((c.L.\mathrm{weight})^{-1}(\chi)\bigr)
     \quad\text{viewed in }\mathbb R.
\]
`exists_pinned_root_coordinates` in `PinnedChevalleyTranslation` gives
reducedness, a point \(x'\) of \(P\)'s apartment and an injection of the
pinned root indices into the relative roots there. Reindexing by
`c.L.index.symm` preserves injectivity. The identity `c.L.root` gives
\(w(\alpha_{\mathrm{index}^{-1}(j)})=v(D.\mathrm{datum}.\mathrm{root}(j))\).
Thus the conjugated root parametrizations have the constants required
by `ChevalleyLieCoordinates.bounds_iff_of_rootCoordinates` in
`FacetPinnedRootBounds`.

Take \(h=g^{-1}\), so the adjoint action in the statement is by \(g\).
The bounds lemma now gives the equivalence for arbitrary \(s,X,z\).
The toral bound is \(s\), and the root bound is \(s-v(\alpha)\) because
the translated root value adds \(v(\alpha)\) to the scalar valuation.
Both \(x'\) and \(h\) were chosen before \(s,X,z\). The argument uses
the specified apartment axioms directly and needs no appeal to the
assignment's validity or unramified descent hypotheses.
