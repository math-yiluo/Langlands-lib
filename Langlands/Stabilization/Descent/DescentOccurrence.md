# A single auxiliary occurrence in the factorization

`DescentOccurrenceStatement` extracts the auxiliary input to the cost
induction of Mœglin–Waldspurger, vol. 2, VI.5.8 (pp. 703–704) and
VII.9.6–7 (pp. 929–932). The cost bounds use vol. 1, III.6.1–2
(pp. 376–382). The statement combines `DescentMaximal.Calculation`
with the restriction of the coefficient recursions in `DescentSubsystem`.

Assume the rank, nonstandard bound, strict comparison, subsystem and
coverage statements. Let $H$ be a family of hosts ready before cost $n$,
and $M$ a family of presentations. Take a triple $T$ with $N(T)\le n$
and a presentation $R$ of $T$ over the places $S$. The calculation $X$
at $R$ supplies an auxiliary occurrence $L=X.L$ and the remaining rows.
Assume `X.Inputs` and realization of $(S,L.\mathrm{system},L.\mathrm{index})$
as a level of a host in $H$.

The calculation includes the two chamber expansions with the normalization
of `NonstandardCorrection`. In particular the distinguished summand
inside the weighted sum has the factor $c|W^{\bar G}|$, with $c$ the
common nonzero scalar. Inside the corresponding chamber average it has
the same stabilizer denominators as the remainder. The second and first
values use $L.\mathrm{second}(t)$ and $L.\mathrm{first}(t)$ in the
charts and Haar measures of $R$. These are the two evaluations in that
order in the discrepancy of VII.9.7 (2). The realization hypothesis
concerns only the selected coefficient system and index. The geometric
construction of the two expansions, nonsaturation of each remaining
row and the local product hypotheses are still required.

`focus` retains this index and all quasi-split inner indices. The
result gives strict cost decrease on the remaining rows and all the
conditions of `Presentation.Exceptional` for `restricted X small`.
This calculation keeps the original tests, germs, chambers and weights.
It gives a `Presentation.Decomposition` at bound $n$ for $R$ itself,
and for any $R_0$ to which $R$ is related by `ExpansionTo`. The latter
requires the matching, tensor expansions and proper terms for the
change of places. There is no requirement that $R$ be the presentation
selected by $M$ for $T$, nor a coverage hypothesis for other particular
entries of the original system.
