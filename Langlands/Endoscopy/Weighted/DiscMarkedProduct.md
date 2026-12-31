# Marked gluing and the rigidified Picard action

Let $X$ be smooth of relative dimension one and separated over a perfect
field. Fix an affine test $S$ given by an algebra over this field, a map
$f:S→A$ to the parameter space, a parameter $a$ and a mark $x:A→X$.
Use the pullback of $a$ and the mark $x∘f$ on $S$. Assume a rigidified
Picard representation $Y$ over $A$ for $a$ and $x$. The commutative
centralizer group $J$ over the characteristic space is smooth and affine.
The group $G$ over the curve is affine, flat and locally of finite
presentation, and the invariant characteristic map $χ$ is affine.

Take coordinates at a finite set of closed points and a reference Higgs
object with chosen bundle sections on the corresponding discs. Assume a
gerbe presentation on the open $O$ of the field space. For an open $rs$
of the characteristic space, require that its inverse image under $χ$ lie
in $O$ and that the parameter away from the discs land in $rs$. Assume
`PunctureSections` for the centralizer torsors. Fix a factorization of
the mark through this complement and a point of the restricted reference
bundle over it. Use the field at this point to define the frame functor.

`discMarking` applies `markingAt` to `loopFrameCoordinates` with the
cover given by `loopFrameCoordinates_cover`. The classifying map takes
values in the group of points of $Y$ over $S$ viewed as an $A$-scheme.
`discMarking_glue` evaluates the gluing map on a local Picard tuple by
applying `framedPoint` to `markedLoop`, including its section at the mark.

For the following assertions require in addition `DiscReferencesRegular`,
so the reference fields on the entire discs land in $O$. The band of the
gerbe presentation gives regular evaluation there. By `exists_free_loop`
the action on the product of Springer fibres has a free orbit. Applying
`markingAt_mul` proves multiplicativity of the classifying point of the
glued torsor. `markedLoopHom` bundles this map as a homomorphism from the
product of local Picard groups, using `loopGroup` for multiplication.

`markedAction` is the induced action on isomorphism classes of framed
Higgs objects. By `markedAction_pair`, translation by $u$ takes the class
of $(m,v)$ to the class of $(m,uv)$. If the framed Higgs groupoid is
thin, `markedPresentation` applies `Marking.presentation` to show that
the map $m↦[(m,1)]$ is equivariant for `markedLoopHom`, meets every orbit
and induces bijections on transporters. Thinness here is an additional
assumption on the Higgs groupoid, distinct from thinness in the given
rigidified Picard representation.
