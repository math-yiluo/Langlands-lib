# Integral and rational sections on one geometric branch

Let $X/k$ be smooth of relative dimension one and separated over a finite
field. Assume $Y=X_{\bar k}$ is integral with noetherian underlying space.
Fix coordinates at the closed points of $X$ and use `geometricCoordinates`
on $Y$. At a closed point $x$ choose a `BranchChoice`, which orders the
embeddings of the residue field into $\bar k$. Let $y_i$ be the point of
$Y$ for embedding $i$.

For a group scheme $H$ over $X$, write $H_Y$ for its pullback. Evaluate
$Y$ on $\bar k$ as a $\bar k$-algebra, with projection $f$ from the resulting
family to $Y$. Fix an isomorphism $f^*H_Y\simeq J$. The multiplicative
equivalence `branchSections` takes a loop in the $i$-th cyclic factor for
$H$ to a section of $J$ on the puncture at $y_i$. It inverts `projectedLoops`
and then transports sections by `punctureComparison` and the group
isomorphism.

* `branchSections_integral` says a loop is integral exactly when the
  resulting section extends to the whole disc at $y_i$. For any commutative
  square of test schemes with vertical isomorphisms after projection,
  `liftSections_square` proves compatibility of section transport with
  restriction by applying the inverse base change equivalence. The transport
  on the whole disc is bijective, so `liftSections_extends` transfers
  existence of an extension in both directions. Apply this to
  `comparison_comm` and use `projectedLoops_integral`.
* When the structure map of $H$ is affine, `branchSections_rational`
  computes the image of the $i$-th component of the cyclic chart of a
  rational section restricted at $x$. It equals the restriction at $y_i$
  of `liftRational` of that section. By `projectedLoops_project`, the chart
  factor comes from restriction along the projected puncture. Cancelling the
  loop equivalence leaves `liftRational_restrict` for this puncture.
