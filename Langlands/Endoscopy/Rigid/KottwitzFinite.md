# The finite tensor calculation for torus isocrystals

For a finite group $G$, a Tate class represented by a cocycle $a$ with
values in $A$, and an integral $G$-lattice $D$, the section of an extension
leads to a pair $(m,b)$ where $m\in D^G$ and $b:G\to A\otimes D$ satisfies
$\delta b=a\otimes m$. This module computes those pairs modulo principal
one-cocycles. It derives the result from the Library's `freeTensorCup` and
`finiteTensor`.

Write $C_x(g)=\sum_t a(g,t)\otimes gt x$ for `normZeroCochain` evaluated
at an arbitrary vector. The proof of `differential` reindexes the last sum
in its coboundary and uses the two-cocycle identity to obtain
$\delta C_x = a\otimes N x$. For `norm_of_boundary`, tensoring on the right
by $m$ induces the zero value on the class of $a$ by the assumed boundary.
The comparison with Tate cohomology is natural, and `tensorCup_invariantRight`
identifies this operation with cup product by the degree-zero class of $m$.
Injectivity of the Tate isomorphism in degree zero therefore gives $m=N x$.

For `section_surj`, the difference $C_x-b$ is now a cocycle. The explicit
isomorphism `finiteTensor` represents its class by $C_w$ with $N w=0$.
Thus $b$ differs from $C_{x-w}$ by a principal cocycle. For `principal_iff`,
if $N x=0$ then the coinvariant class of $x$ is killed by the group order.
The same isomorphism identifies that torsion class with $[C_x]$, so that
$N x=0$ and $C_x$ principal together are equivalent to vanishing in the
coinvariants.
