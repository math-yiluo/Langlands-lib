# Interpolating on a translate

`shiftedCharacterInterpolation` proves the character independence input to the trace comparison in Labesse (1990), Proposition 9, pp. 527–528. For each $x$, choose $y$ with both $y$ and $yx$ in the submonoid $C$. Two characters agreeing on $C$ agree at $x$ by cancellation of the unit at $y$. Thus restriction followed by passage from units to scalars is injective.

Dedekind independence (`linearIndependent_monoidHom`) now makes the restricted characters a basis of their span in $C\to K$. On that basis prescribe the values $\varphi(\chi)/\chi(z)$, and extend the linear functional from the span to the whole function space by `LinearMap.exists_extend`. Multiplication by $\chi(z)$ gives the required value on the translated function.
