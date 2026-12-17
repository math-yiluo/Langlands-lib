# Gluing cuspidal tests from compact local matching

`Langlands.Endoscopy.SimultaneousTransfer.cuspidalGluing` proves
[`CuspidalGluingStatement`](Elliptic.md#local-comparison-and-gluing).
Given local comparison, stable determination for each datum and a transfer
map $T$ satisfying the row equations, it proves the inclusion

$$
D.\mathrm{cuspidalTarget} \subseteq T(D.\mathrm{cuspidal}).
$$

The support, local matching and cutoff properties enter as hypotheses of
`Diagram.LocalComparison`. The proof uses no separation axiom on the space
$\Omega$ of parameters.

## Matching all rows by one test

Fix an automorphism-invariant stable cuspidal family $y$. Write $R_j(f)$
for the source row `regularRow` and $S_j(y)$ for the stable value
`regularEval`. An index $j$ lies over $U$ if $\pi(j)=\mathrm{some}(\xi)$
for some $\xi\in U$.

In `Diagram.LocalComparison.exists_matching_test`, choose a compact set $K$
over which all indices with $S_j(y)\ne 0$ lie. At each $\eta\in\Omega$,
`germs` gives a compact open neighborhood $U_\eta$ and a test with cuspidal
class matching $y$ over $U_\eta$. By `IsCompact.elim_finite_subcover`,
there is a finite set $s$ of centres whose neighborhoods cover $K$.

For any finite set $t$ of centres, the induction constructs a test $f$ with
cuspidal class such that

$$
R_j(f)=\begin{cases}
S_j(y) & \text{if } j \text{ lies over some } U_\eta \text{ with } \eta\in t,\\
0 & \text{otherwise}.
\end{cases}
$$

Use the zero test for the empty set. To insert $\eta$, let $g$ be its local
solution. Since the class map is linear and the cuspidal classes form a
submodule, $[g-f]$ is cuspidal. Apply `cutoff` to $g-f$ on $U_\eta$ to
obtain $c$ with cuspidal class. The new test $c+f$ still has cuspidal class.
Over $U_\eta$ its row is

$$
R_j(c+f)=R_j(g)-R_j(f)+R_j(f)=S_j(y).
$$

This also gives the required value on every overlap. Elsewhere $R_j(c)=0$,
so the previous row is unchanged. For $t=s$, every nonzero $S_j(y)$ occurs
over a chosen neighborhood, and when $S_j(y)=0$ both branches give zero.
This includes all indices with $\pi(j)=\mathrm{none}$.

## Passing to stable classes

For each elliptic datum $e$ and selected regular index $k$, take $j=(e,k)$.
By `Diagram.Transfers`, evaluation of $T[f]$ at this coordinate gives
$R_j(f)$, hence $S_j(y)$. Thus the selected evaluations of $(T[f])_e$ and
$y_e$ agree. By [`Matching.Determines.eq_of_eval_eq`](TransferDescent.md)
these classes are equal. Equality in every component gives $T[f]=y$,
so $[f]$ is the desired cuspidal preimage.
