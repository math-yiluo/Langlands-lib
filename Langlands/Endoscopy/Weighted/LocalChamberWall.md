# The normal line for adjacent chamber heights

This is a geometric step in deriving the orthogonal family of local heights
used in Halleck-Dubé §16.1. Work in a Euclidean space with a finite set of
roots `R` and a subspace `A`. For two chambers `P` and `Q` adjacent along
`v` in `A`, `ChamberWall` records a point of `A` whose positive roots belong
to both chambers and whose vanishing roots are exactly those with restriction
in the line through `v`. This includes roots restricting to zero.

Take interior points $x,y$ for the respective chambers. Simplicity of $v$
and $-v$ gives $\langle v,x\rangle>0>\langle v,y\rangle$. The point
$$ z=-\langle v,y\rangle x+\langle v,x\rangle y $$
lies in the wall. Roots restricting off the normal line have the same strict
sign at both interior points and retain it at $z$. This proves `nonempty`.
For a root in `P` outside `Q`, its restriction must be a multiple of $v$,
and testing at $x$ shows the multiple is positive. Thus `changed_pos`
gives strict positivity on $v$ itself.

For the relative roots of the local datum, realize the face of $z$ by an
integral cocharacter. At a point of the radical of the chart for `Q`,
`LocalFaceProjection` gives orthogonality of the height for `P` to the
fixed central flat of this face. By `mem_faceSpace` and the identification
of the face space with that flat, this includes the entire orthogonal
complement of $v$ in `A`. Taking the double orthogonal complement proves
`LocalLieFamily.exists_neg_chamberHeight_smul`. The scalar here is real
with no sign assertion.
