# Support of scaled reductions

For a geometric vector $X$, a torus point $h$ with the valuations prescribed by $v$, and a scalar $c$ of valuation $d$, consider the vector

$$Y=c^{-1}\operatorname{Ad}(h)X.$$

`Reduced` records the integrality of the coordinates of $Y$ and their residues $Z$. Such a $Z$ exists for every $X$ satisfying the split bound at $(v,d)$. A coordinate of $Y$ has nonzero residue exactly when its valuation is zero. `Reduced.active` therefore detects equality in the original bound at $d$ for some toral coordinate, or at $d-v(a)$ for the indicated root coordinate. For an extended rational vector, `leading_active` detects the same equalities by the kernel of the graded reduction and the agreement of the tame and geometric valuations. This identifies the supports even when no prescribed tame power exists at $d$.

## One operator for all scalars

Suppose that $g$ belongs to the full rational fixer at $v$ and that an origin model for the chart and a split chart is given. Choose an integral section over the conjugate of $g$ by $h$ as in `FacetNonTameShift`. Let $T$ be the adjoint action of its reduction, in split coordinates. The section preserves the integral lattice. The `adjoint` property of the origin model identifies the reduction of its action on $Y$ with $T Z$. In the generic fibre this action gives $c^{-1}\operatorname{Ad}(h)\operatorname{Ad}(g)X$. Thus the same $T$ transports every scaled reduction (`exists_represents`). Combining the two support tests above with `edge_source` gives `Represents.source` once the coset condition on $T$ is known.

## Testing the cosets

The realization of the transport implies that automorphisms fixing the tame field act coefficientwise in the split coordinates (`PositionDescent.smul_expand_of_fix`). A vector with coefficients in the tame field is fixed by these automorphisms. The rationality of $g$ leaves this true of its image, so `PositionDescent.coords_mem_of_fixed` puts the image coordinates in the tame field. At an active output $b$ of the scaled reduction, one of these nonzero coefficients has valuation $d-v_b$. Its denominator is prime to the residue characteristic by `PositionDescent.val_tame`.

`Represents.preserves` applies this reasoning twice. A residue toral vector lifts through the tame piece of depth zero by `exists_toral_lift`, and the shift does not alter it. For a root basis vector, take that same basis vector in the geometric coordinates and take $c$ equal to the root character evaluated at $h$. Scaling cancels the multiplier exactly, with $d=v(a)$. Thus the input to $T$ is the desired residue basis vector in each case. Only the vector before the shift needs tame coordinates.
