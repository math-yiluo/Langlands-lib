# Comparing two presentations on occurrence spaces

This internal reduction gives a sufficient condition for changing the positive presentation used in `MarkedWords`. It also transfers descent of the paired operators. The two residual packets may have different numbers of occurrences.

## Resolving the traces

For two finite families of representations on $V_k$ and $U_j$, `TwoResolutions` consists of equivariant maps $F_{kj}:V_k\to U_j$ and $B_{kj}:U_j\to V_k$ satisfying

$$
\sum_j B_{kj}F_{kj}=1_{V_k},\qquad
\sum_k F_{kj}B_{kj}=1_{U_j}.
$$

These are only the diagonal identities. The first implies that the maps out of each $V_k$ jointly separate vectors. For admissible representations, suppose $F_{kj}T_k=S_jF_{kj}$ for two families of endomorphisms. `TwoResolutions.trace` applies the diagonal trace formula of `Aubert.Twisted` to each $V_k$ using the first identity. Interchanging the finite sums leaves, at each $U_j$, the sum of twisted distributions with operators $F_{kj}T_kB_{kj}$. Linearity of finite-rank trace permits summing the operators first. Their sum is $S_j$ by the compatibility and the second identity. This proves equality of the two sums of twisted distributions on every test.

## Changing the presentation

`OccurrenceResolution` specializes this construction to the actual induced representations for two presentations $q,p$ of a single parameter, indexed separately by all residual occurrences. `Carries` expresses compatibility of the forward maps with two paired normalizer operators. `OnGenerators` asks for one compatible lift in $p$ of the component of each residual, permutation and reflection generator for $q$.

Assume the action laws for $q$ and descent for $p$. In `transport` the unit and multiplication laws extend the generator condition to the monoid they generate, which is the full normalizer by finiteness and the subgroup generation theorem. Constancy on fibers for $p$ then permits any lift of the same component. In particular a kernel element transports to the identity. Applying joint separation to a residual occurrence of each support class proves `descent` for $q$.

`value` applies the trace formula with the two self-intertwining operators, keeping the common ambient normalization. `marked` uses the shifted word of $p$ at the component of a word of $q$ plus the Arthur representative. The two Arthur shifts cancel, so `transport` applies and gives the desired marked trace on every test. This supplies a comparison even on the restricted overlap tests used in the ordered calculation. The resolutions and their generator compatibility are hypotheses. The argument does not construct parabolic comparison maps or assume an identification of the residual occurrence sets.
