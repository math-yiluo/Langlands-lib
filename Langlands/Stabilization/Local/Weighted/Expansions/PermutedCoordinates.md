# Permuted inducing summands

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, pp. 330–332, uses the permutation of the inducing
summands to find the contributing components in (6) and (7). The derived
lemma `PermutedCoordinatesStatement` treats both decompositions.
The variable group is the ambient group in (6) and the subgroup in (7).

`PermutedCharts` assumes a finite equivariant decomposition $E$ with
admissible coordinates. The twist factors as $ac$, where $c$ changes
the function argument and applies the inducing operator $B$ with a
scalar modulus factor. The maps $F,T$ evaluate functions before and after
this change. In (7) these evaluations take place on the subgroup.
The inducing projections $\epsilon_j$ give the function coordinates
$f_j E_j$ and $t_j p_j$ by evaluation. The maps $t_j$ are injective.
For $k=\rho(j)$, where $\rho$ is the specified permutation,
$\epsilon_k B=A_{jk}\epsilon_j$ on the space of inducing values.
The final operators $a,b_j$ have paired factorizations from $p_j$
to $E_j$ in the sense of `RankOne.NormalizedPath`, with comparisons of
the raw families on open sets and common multipliers at each step.

The result constructs `TwistBlocks` whose fixed indices correspond
exactly to fixed indices of $\rho$. On such a summand, `FixedAction`
specifies a model by its equivariant identification and the operator
built from $A_{jj}$, the same scalar and argument change, and $b_j$.
The corresponding diagonal block of the full twist is identified
with that model. Thus the action on the induced summands is deduced
from the permutation on values and the analytic comparisons. Existence
of the inducing decomposition and the analytic data remains an input.
