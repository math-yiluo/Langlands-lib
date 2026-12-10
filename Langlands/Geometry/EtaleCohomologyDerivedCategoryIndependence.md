# Independence of the cohomology pullback from the derived category

`cohomologyPullback_eq_of_hasDerivedCategory` compares the pullback natural transformations on ordinary small étale cohomology formed using two choices of derived categories. Ordinary cohomology is the right derived functor of sections, so the two transformations have the same source and target.

For a map \(g:Z\to Y\) and a sheaf \(B\) on \(Y\), take injective resolutions of \(B\) and \(g^*B\). Exactness of \(g^*\) makes the pullback of the first resolution's augmentation a quasi-isomorphism. The acyclic-resolution lift extends the identity of \(g^*B\) along this augmentation to a map into the second resolution. The formula `cohomologyPullback_resolutionLift` computes both cohomology pullbacks from this same lift. Cancelling the comparison with the cohomology of the first resolution gives equality at \(B\), and natural-transformation extensionality gives equality of the pullbacks.
