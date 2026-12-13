# Reflection of the adjacent pivot

This gives the change of variables underlying Shahidi's formula (4.2.2) on p. 101 of *Fourier transforms of intertwining operators and Plancherel measures for GL(n)* (1984), using the positive permutation matrices in `Geometry` and the JPSS dual functions in `RankinSelberg.FunctionalEquationStatement`.

Let $r=m+1$ and let $w_r$ be the unsigned long Weyl matrix. `adjacentBlockWeyl_eq_long` identifies the cyclic block permutation with $w_{r+1}\operatorname{diag}(w_r,1)$ after numerical reindexing. The proof compares entries, including the last column. Conjugation of the diagonal blocks and the definition of the lower radical then give

$$A(w_r\,{}^tg^{-1},X)=w_{r+1}\operatorname{diag}({}^tg^{-1},1)\operatorname{upper}(X),$$

where $A$ is `rectangularExchangeSecondArgument` at gap one. Thus `adjacentExchangeTranslate` first casts the rank of the larger Whittaker function along $1+m=m+1$ and then translates by the upper column $X$. Taking its first dual and the second dual of the smaller inverse Whittaker function yields the two functions in `corankOneIntegrand`. The determinant exponent changes from $1/2-s$ to $s-1/2$.

`adjacentExchange_eq_dual_corankOne` applies this identity to a right-invariant quotient measure. The change of variable factors as quotient reflection followed by right translation by $w_r$. Reflection is involutive, so this composite carries the reflected measure to the original measure. The measurable equivalence gives both equality of integrals and equivalence of absolute convergence. This step uses no functional equation or central character identities.
