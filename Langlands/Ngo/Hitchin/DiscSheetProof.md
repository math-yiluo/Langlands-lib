# Generic rotation and orders of a point parameter

`Langlands.Ngo.Hitchin.discSheet` proves
[`DiscSheetStatement`](DiscSheet.md). This is the local calculation of the
rotation and orders in the tame sheet criterion of
[`TameSheetLoop`](TameSheetLoop.md). It uses the given branch,
coordinates, field automorphism and compatible endomorphism of the branch
ring.

Write $O=k[[t]]$, let $F$ be the extension of $k((t))$ and let $B$ be the
integral closure of $O$ in $F$. The lift $m\colon\operatorname{Spec} B\to Z$
induces a monomorphism to the cover over the disc. The point parameter $x$
is supported at the image $y$ of the closed point of $B$.

## The marked fibre

Compose `c.integerEquiv` with the constant coefficient map to get
$q\colon B\to k$. It is surjective by `Coordinates.integerEquiv_C`.
On $O$ it is the constant coefficient map since `Coordinates.integerEquiv_base`
expresses the base map by expansion, which preserves the constant coefficient.
Thus $j=\operatorname{Spec} q$ is a closed immersion over the disc origin.
The surjection $q$ is local, so $m\circ j$ has image $y$.

The [length-two truncation argument](DiscCentre.md) identifies the fibre
of the disc over its centre with the reduced origin. The monomorphism into
the pullback cover then identifies the inverse image of the reduced mark
on the branch with $j$. In particular, [`branchIdeal_maximal`](DiscSheetBranch.md)
shows that the pulled back ideal is maximal. Here finiteness of $p$ supplies
separatedness.

## The generic test and its orders

Restrict $m$ to $\operatorname{Spec} F$ to obtain the generic lift. The
inclusion $k((t))\to F$ supplies the map to the puncture and the field
automorphism $\theta$ supplies the rotation. In
[the evaluation module](DiscSheetEvaluation.md), `rotation_generic` proves
that rotation preserves the map to the puncture, `rotation_lift` uses the
compatibility with $\psi$ to translate the lift by $\tau(h^{-1})$, and
`rotation_ring` identifies the induced action on global sections with
$\theta$.

For $g\notin\langle h\rangle$, also $g^{-1}\notin\langle h\rangle$.
The stabilizer hypothesis implies $\tau(g^{-1})(y)\ne y$, so the translated
branch misses $y$ at its closed point. On every sheet `branch_parameter`
identifies the evaluated unit with the image in $F$ of a generator of the
corresponding inverse image ideal. Applying [`branch_orders`](DiscSheetOrder.md)
to the maximal ideal at the identity and the unit ideals outside
$\langle h\rangle$ gives orders one and zero respectively.
