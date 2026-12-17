# Geometric stabilizers under a quasi-lift

Bao Châu Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 7.5.4,
printed p. 124, reduces a freeness assertion to the abelian action in
Proposition 7.5.1 by restricting an action along a quasi-lift. This statement
isolates the stabilizer assertion in that reduction.

For a group scheme acting on an $S$-scheme $X$,
`GroupScheme.SchemeAction.HasFiniteStabilizers` requires the fibre of the
stabilizer scheme at every $x\colon\operatorname{Spec}K\to X$, with $K$
algebraically closed, to be finite over $K$. The fibre includes its full
scheme structure.

`AbelianScheme.QuasiLiftStabilizersStatement` considers a commutative group
scheme $P$ over a field $k$, an abelian variety $A$ over $k$, and
homomorphisms $q\colon P\to A$ and $a\colon A\to P$ with $q\circ a=[N]$
for $N$ a positive integer. It asserts that $a$ is finite and that restricting
any $P$-action with affine geometric stabilizers along $a$ gives an $A$-action
with finite geometric stabilizers.

Only the multiplication identity is needed from the quasi-lift. This form
therefore works over an arbitrary field without a maximality assumption on
$q$ or a condition on the characteristic relative to $N$. It concerns the
stabilizers alone. The cohomological freeness in the corollary also requires
a separate argument for the action of the abelian variety.
