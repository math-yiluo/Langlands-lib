# Descending the annihilator of proper induction

`TraceImage.Separation.reduction` proves the implication `Reduction`. Its
four hypotheses are `FiniteLifts`, `InductionRestrictionStatement`,
`FiniteInduction` and `TemperedIntersection`.

## Finite-length traces

`traceSpan_le_finiteTraces` treats a generator of the trace span as the
trace of the smooth representation twisted by the imaginary height
character. Local constancy of the height gives the open kernel. The twist
preserves admissibility and finite length. Invariance of the twisted
height under the automorphism gives the same character on the two sides
of the intertwining relation. Multiplying the intertwiner by the phase at
the origin now gives precisely `imaginaryTrace`.

## Induction on the dimension bound

`mem_finiteProper` considers a finite-length virtual trace $x$ vanishing on
all tests annihilating `below M n`. It proves $x\in\mathrm{finiteProper}(M)$
for every $n\leq\dim M$. At zero there are no generators, so $x$ vanishes
on every test.

For the step from $n$ to $n+1$, take the lifts $L_i$ of `FiniteLifts`
with actual constant terms $C_i$ and transposes $I_i$. If $f$ annihilates
`below M n`, then $C_i f$ kills proper induction on the corresponding
Levi by the filtration clause of `InductionRestrictionStatement`.
For each $t$ in `below M (n+1)`, the graded formula supplies $y_i$ such
that $t-\sum_i I_i y_i$ belongs to `below M n` and
$t(L_i C_i f)=y_i(C_i f)$. Evaluating at $f$ yields

$$
t\left(f-\sum_i L_i C_i f\right)=0.
$$

Consequently $x-d$ annihilates every such $f$, where
$d=\sum_i(x\circ L_i)\circ C_i$. The pullback clause of `FiniteLifts`
puts each $x\circ L_i$ in the finite-length span. Thus $d$ belongs to
`finiteProper M`, and `FiniteInduction` keeps $x-d$ in `finiteTraces M`.
Apply the induction hypothesis to $x-d$ and add back $d$.

## The test space

Choose the full annihilator of `proper M`. The theorem `stability` gives
both required closure properties. For a member of the trace span vanishing
on this space, the induction above applies with $n=\dim M$.
`TemperedIntersection` then gives membership in `proper M`.
