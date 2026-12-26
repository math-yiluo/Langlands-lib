# Ramification over the diagonal quotient

Let $C$ be the ring of the first quotient chart and $A$ the ring of its cyclic
cover. For a finite lift with field $T$, let $q$ be a maximal ideal of the
integral closure of $A$ in $T$. Write $Q=q\cap A$ and $P=Q\cap C$.
`baseRamificationIdx` uses the composite map from $C$ to the integral closure.

The tower law gives
$$
e(q/P) = e(Q/P)e(q/Q).
$$
In `baseRamificationIdx_tower` the middle ring is any Dedekind domain.
The embedding through its fraction field gives torsion freeness and hence
flatness of the normalization. On the diagonal cover `deck_ramificationIdx`
gives $e(Q/P)=1$. Consequently the index over the quotient divides the order
of the ambient Weyl group by `FiniteLift.ramification_dvd`.

Assume the Weyl group order is a unit in the constant field and take a tuple
of sections and a tame resultant. The pullback of the lower discriminant is
the endoscopic discriminant times a sign and the square of the resultant.
Nonvanishing downstairs implies nonvanishing of the endoscopic factor at $Q$,
so `ramification_of_endoscopic` gives index one. Thus any ramification away
from the marked place lies above the exceptional set of `DiagonalExceptionalPlaces`.

For transverse sections, `FiniteLift.ramified_listed` places $P$ in the lower
list of every `BranchList` for the tuple when $e(q/P)\ne 1$ and $P$ is unmarked.
At such a place the parameter is nonzero. The three cases of `transverse_cases`
then leave only a simple endoscopic zero at $Q$, with nonvanishing resultant
and even ramification index. This argument concerns the first affine chart.
