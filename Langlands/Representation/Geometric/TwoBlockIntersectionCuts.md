# Cuts for minimal two-block representatives

For a minimal representative from a block shape to its reversal,
`firstTargetCut` counts the coordinates in each source block sent to the
first target block. The destination labels are nondecreasing on a source
block, so the first-target coordinates form an initial interval. The
coordinate equivalence for the source block decomposition and the Weyl
permutation identify the disjoint union of these intervals with the
coordinates of the first target block. This gives the formula for the
sum of the cuts.

For source sizes \(r,s\), `TwoBlockIntersectionCutsStatement` states that
the first cut \(l\) lies between \(0\) and \(\min(r,s)\), and the second
cut is \(s-l\). The two intervals determine all destination labels, because
there are two target blocks. The uniqueness theorem for minimal
representatives with prescribed destination labels then gives injectivity
of the first cut. The inverse block reversal has \(l=0\), so injectivity
identifies it as the unique representative with that cut.

These are finite combinatorial consequences of the minimal Weyl
representative condition used in the geometric lemma.
