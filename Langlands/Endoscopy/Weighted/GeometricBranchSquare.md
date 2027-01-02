# The disc square and group projection on a geometric branch

Let $X$ be smooth of relative dimension one and separated over a finite field
$k$, and write $Y=X_{\bar k}$. At a closed point $y$ of $Y$ the coefficient
ring `atPoint` for the test $\bar k$ is a field. `geometricField` transports
the field structure along `DiscProduct.atPointEquiv`.

Choose coordinates at the closed places of $X$ and a cyclic enumeration at a
place $x$ by a residue embedding and its degree. For an index $i$ in this
enumeration, take $y$ to be the corresponding geometric point. The square
`BranchChoice.branchSquare` identifies the disc and puncture for this
coefficient field with those for $\bar k$. It uses `discChange` and
`punctureChange`, including the cyclic correction. The commutativity is
`punctureChange_comm` from `GeometricDiscProjection`.

Suppose also that $Y$ is integral and Noetherian as a topological space.
Take a group scheme $H$ on $X$ and an identification of its pullback to the
family of $Y$ at the test $\bar k$ with a group $J$ on that family.
`groupProjection` maps the corresponding geometric disc group to the original
disc group over the corrected projection. It applies the inverse of
`branchModel` and then the first projection of the pullback.
`branchLoops_projection` proves that projecting the geometric loop of a
cyclic factor gives the original loop precomposed with the puncture map of
the square. This is `readDisc_branchLoops` on underlying scheme maps, with
the composition reassociated.
