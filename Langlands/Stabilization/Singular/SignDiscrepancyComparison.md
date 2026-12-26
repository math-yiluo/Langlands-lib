# Comparing the adjoint discrepancies of quasi-split models

The construction in R. Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983), pp. 291–292, uses an adjoint twisting class as input to the boundary map in (2). To compare two choices of that input one must identify their quasi-split models as well as the two cocycles. `SignDiscrepancyComparisonStatement` is a derived comparison for this step.

Let $F$ have characteristic zero and let $U$ be the spectrum of an algebraic closure of $F$ over $F$. Suppose $G,H$ are quasi-split over $F$ with adjoint quotients $q:G\to A$ and $p:H\to B$. Take local isomorphisms $e:G\to J$ and $f:H\to J$ on $U$ to a common group. Suppose their discrepancies for the inner actions are the Čech cocycles $\xi,\zeta$ respectively. Thus $e_u(\xi_{uv}\cdot x)=e_v(x)$ and likewise for $f$.

Then there are an $F$-isomorphism $i:G\to H$ and $b\in A(U)$ such that for every test scheme and pair of maps $u,v$ to $U$,
$$
 i_{\mathrm{ad}}\bigl(b_u^{-1}\xi_{uv}b_v\bigr)=\zeta_{uv}.
$$
Here $i_{\mathrm{ad}}$ is induced by the given quotient maps. This formulation precedes evaluation on Galois elements and the subsequent lifting through a simply connected cover.
