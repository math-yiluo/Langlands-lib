# Loops on a geometric disc in cyclic coordinates

Let $X$ be smooth of relative dimension one and separated over a finite
field $k$, with integral noetherian geometric curve $Y=X_{\bar k}$.
Choose formal coordinates $\delta$ at the closed points of $X$, and at
one such point $x$ choose a `BranchChoice` and a cyclic index $i$.
Write $y$ for the associated geometric closed point. Let $b:Y\to X$
be the projection and $f:Z\to Y$ the family projection for the test
$\bar k$ over $\bar k$. Write $c$ for the coordinate disc of $x$ and
$d$ for the family disc over $Z$ at $y$ in `geometricCoordinates`.

`BranchChoice.discProjection` is the morphism $r$ from the source of $d$
to the source of $c$ given by `discChange` followed by the map of the
disc with extended coefficients. This includes the inverse Frobenius
correction built into `discChange`. The comparison of full discs and the
original coordinate identification give $cr=bfd$. On punctures,
`overPuncture` is the corresponding morphism over the source of $c$,
by `punctureChange_comm` and the identity for the coefficient ring itself.

Given a group scheme $H$ on $X$ and $e:f^*b^*H\simeq J$, `branchModel`
identifies $r^*c^*H$ with $d^*J$ using `CurveFrame.discModel`.
`branchLoops` takes a loop of $c^*H$ in the common cyclic coefficient
algebra to a loop of $d^*J$ on the geometric disc, evaluated at its own
coefficient ring. It composes `branchSections` with `punctureLoop`.
It identifies the positive loop images since both characterize extension
of the puncture section to the full geometric disc.

`readDisc_branchLoops` proves that the resulting loop read in the model
$c^*H$ is the original loop precomposed with `overPuncture`. The proof
projects to $H$, using `readDisc_fst`, `punctureLoop_fst`, and the
adjunction formulas for the lifted section and the projected loop.
Consequently, for a second triple $H',J',e'$ and disc homomorphisms
$j:c^*H\to c^*H'$ and $v:d^*J\to d^*J'$ intertwined by the two model
isomorphisms after pulling $j$ back by $r$, `branchLoops_map` sends
postcomposition by $j$ to postcomposition by $v$. This follows by
injectivity of `readDisc` and its compatibility with these maps.
