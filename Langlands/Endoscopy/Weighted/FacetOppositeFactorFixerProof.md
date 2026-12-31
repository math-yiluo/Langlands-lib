# The right opposite factor fixes the chart position

`oppositeFactorFixer` proves `OppositeFactorFixerStatement`. For a relative
root element \(z\) moving the chart position \(v\), let \(l,r\) belong to
the opposite root group and suppose \(lzr\) normalizes the prescribed
maximal split torus. The conclusion is that \(r\) fixes \(v\).

The proof supplies the two inputs of
`oppositeFactorFixer_of_splitLattices` in `FacetSplitOppositeFactor`.

* `kpLieGaloisTransport` intertwines the Galois actions on the building
  and the Lie filtration over a finite Galois extension.
* `facetTameSplitFullLattice_of_chevalley` compares the chart bounds
  with that filtration on **all** Lie vectors over a tame splitting
  field. It uses `facetChevalleyDescent` for pinned coordinates with
  root scalars of order zero, and `kpSplitChevalleyLattices` for the
  filtration in those coordinates. For ramification index \(e\), the
  latter calculation uses position \(ev\) and depth \(ed\) to test the
  chart bound at depth \(d\).

Together these results allow `exists_aligned_fixer_of_splitLattices` to
identify the chart fixer with the bounded stabilizer of a point in the
prescribed apartment. In particular the point parahoric lies in the
fixer. Thus \(z\) lies outside that parahoric and the rank-one argument
of `Chart.KPFixerAt.fixes_rightFactor` applies.
