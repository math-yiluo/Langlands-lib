# Proof of integral interpolation for positive loops

Use `sectionPositive` to express the two loops as sections over $K[[t]]$. For the closed fibre $Y$ of $G$, `Interpolation.restriction` is the ring map induced by the projection $Y\to G$ in canonical affine coordinates. Its effect on scalars is reduction modulo $t$. Restricting to $Y$ and evaluating at the reduction of a section gives the reduction of its coordinates by `baseChangeSectionHom_fst`.

Smoothness and connectedness over the residue field imply that $Y$ is integral. Its coordinate ring $T$ is smooth over $K$, so $B=T[u]$ is a finite type domain. Use the two reduced sections on $T$ and specialize $u$ to $0$ and $1$, respectively. This separates the parameter points even if the reductions coincide.

The coordinate algebra of $G$ is smooth over the disc. Apply `discInterpolation` to the above restriction followed by the inclusion into $B$ and to the coordinates of the two sections. The resulting algebra map into $B[[t]]$ defines a positive loop. `positivePoint_map` verifies the two specializations by applying the spectrum functor to the equalities of coordinate maps and cancelling the affine isomorphism.
