# Cartan indices in the comparison of Weil factors

`LieKernel.cartanIndex P x` is the Weil index on the Cartan subspace at $x$ of the phase

\[
 v\longmapsto\psi\bigl(B_P(v,v)/2\bigr).
\]

This separates out the Cartan term of `WeilRootChangeStatement` so that two root computations can use the same Cartan. In `cartanIndex_eq`, compatibility at $x,z$ gives an isometry of the Cartans for the same character. The target restriction is symmetric and nondegenerate by symmetry of the ambient pairing and regularity at $z$. Apply `WeilProof.weilIndex_halfPhase_linearEquiv` to the equality of phases under this isometry. `gamma_ne_zero` separately deduces nonvanishing of the ambient index from its norm in `weil`.

`ratio_of_common_indices` gives the algebra needed when the two ambient indices $g,h$ change to $g',h'$ with common Cartan indices $r,r'$. Suppose

\[
 g'r=gr's,\qquad h'r=hr't,\qquad qt=s,
\]

where $s,t,q$ are complex units. If $g,h'$ are nonzero and $\lVert r\rVert=1$, then $q=g'h/(gh')$. After clearing the denominator, multiply by $r$, use the three equations and cancel $r$. No hypothesis on $r'$ is needed for this cancellation.
