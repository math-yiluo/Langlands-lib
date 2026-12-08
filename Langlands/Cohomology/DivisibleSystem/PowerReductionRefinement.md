# Interpolating the powers in an inverse system of reductions

Let \(L\) be an inverse system in an \(R\)-linear abelian category, let
\(a\in R\), and let \(r:\mathbb N\to\mathbb N\) satisfy \(n\le r(n)\).
The predicate `IsPowerCokernelSystem` says that \(L_m\to L_n\) is the
cokernel of \(a^{r(n)}\operatorname{id}_{L_m}\) for \(n\le m\).
For example, in a discrete valuation ring, reductions modulo powers of
a parameter of valuation \(e>0\) have \(r(n)=en\) when measured in
powers of a uniformizer.

The interpolated system `refinedPowerSystem` takes the cokernel of
\(a^n\operatorname{id}_{L_n}\) at stage \(n\). The original
transitions induce maps on these quotients. A morphism out of the
interpolated stage \(m\) that kills \(a^n\) gives a morphism out of \(L_m\)
that kills \(a^{r(n)}\). It factors through \(L_n\) and then through
its quotient by \(a^n\), using the epimorphism \(L_m\to L_n\) to check
the second factorization. This proves the cokernel property for the
interpolated transitions.

When \(r\) is nondecreasing, `refinedPowerReindexIso` identifies the stage
\(r(n)\) of the interpolated system with \(L_n\) via the cokernel property
of \(L_{r(n)}\to L_n\). The comparison commutes with the maps induced by
morphisms of the original systems. Since \(n\le r(n)\), the opposite
reindexing functor is initial. Thus `refinedPowerLimitIso` identifies
the two limits after applying any functor to the stages for which the
limits exist.
