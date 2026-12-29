# A split direction of the frame and its Levi

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.4, pp. 149–154, uses a centralizer of a split direction and the inclusion of the resulting Levi in (4). Here the input is **any** split subtorus of the original fixed torus $W$ and a rational member $x$ of the rebased Lie class with its `TorusAt` identification. This construction leaves the choice of the direction coming from the endoscopic datum separate.

Write $a$ for the split subtorus and $j$ for the embedding of $W$ at $x$. `TorusAt.Placement` records a smaller Levi in `Family.Restriction` whose defining centralizer is that of $j\circ a$, together with the equality of the image of its base vector with $x$.

`DiagramFrameOrbit.exists_levi` takes a generic cocharacter with the same centralizer as the split torus. Its affine dynamic centralizer represents the required subgroup. `splitTorusCentralizerReductive` proves connected reductivity.

For `TorusAt.exists_placement`, the image of the split subtorus lies in the full Lie centralizer represented by $j$. The whole-torus tangent factor `Lie.torusCentralizerTangentFactor` therefore lifts $x$ to the Lie algebra of the smaller Levi over the ground field. Its defining equation gives both the required image and membership in the transported class. This supplies the smaller group and vector used by `Restriction.quotientEquiv` and `Restriction.equiv`.
