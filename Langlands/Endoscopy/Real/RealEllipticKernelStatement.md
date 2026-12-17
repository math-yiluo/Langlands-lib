# The diagram coboundary and the kernel of the vector representation

For type $D_{m+1}$ with $m>0$, write $X$ for the spin weight lattice and $\theta$ for the change of sign of the last axis. `RealEllipticKernelStatement` states that for every commutative group $C$ the image of
$$ d\longmapsto d/(d\circ\theta),\qquad d\in\operatorname{Hom}(X,C), $$
is exactly the subgroup trivial on the $m$ ordinary vector characters. The file states this criterion and uses its complex specialization as a hypothesis.

This is a lattice calculation for the choice of diagram-fixed diagonalizer in the elliptic splitting invariant of Kaletha–Mezo, Lemma 6.10.5, as used in the real comparison of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1. In additive notation the ordinary axes and the half-sum $s$ form a basis. The ordinary axes are fixed and $s-\theta(s)$ is the last axis. That axis can be assigned any value in $C$, since a coroot joining it to an ordinary axis pairs with it to give $-1$. In particular there is no divisibility requirement on $C$ in the criterion.

## Lifting actions over the complex numbers

`EllipticKernel.square_root` uses the cocharacter product expansion to take a square root of any complex spin torus point. `square_eq` shows that two points with the same vector coordinates have equal squares. Indeed the square of their value at $s$ is the product of the vector coordinates, which accounts for the only remaining basis value.

Assume the vector representation and torus data of `EllipticPosition.VectorTorus`. If two group elements have the same matrix, their ratio lies in the torus with trivial vector projection by `kernel_difference`. To determine the action of a group automorphism on an embedded torus point, `lift` first compares the images of a square root at the matrix level. Squaring removes the kernel ambiguity whenever the proposed action on torus points respects squares.

`diagram_action` applies this argument to the permutation exchanging the two final axes. `quasi_action` treats complex conjugation combined with this permutation for even $m$, and complex conjugation alone for odd $m$. Both require the corresponding matrix identity for the group automorphism.

## Preserving the chosen embedding

If $A$ acts by the diagram permutation in the vector representation and $\rho(Ah)=\rho(h)$, then $Ah=h\iota(u)$ with trivial vector projection of $u$. The coboundary criterion gives $u(d\circ\theta)=d$, so $h\iota(d)$ is fixed by $A$. `diagonalizer` shows that this replacement preserves the image of a diagonal Lie element in the equivariant realization and the conjugation map on the entire spin torus. The matrix of the new representative itself need not equal that of $h$.
