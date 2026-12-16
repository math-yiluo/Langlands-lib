# Products of local traces in central sector sums

`KPTraceCoverData.IsSectorModel` records an irreducible admissible unitarizable model, isotypic on the given summand, with the prescribed local central and coefficient characters. `exists_sectorModels` chooses these models at every finite place for every member of a fixed central sector expansion. It applies `exists_fixedCentreComponent` with no ordinary lift requirement. In particular, the choice requires no local ellipticity condition on the summands.

Fix the finite set $Y$, local models and measures, the full central character, its quotient central measure, and the averaged covered factors outside $Y$. For prescribed tests $f_v$ put

$$R_j=d_j\prod_{v\in Y}\operatorname{tr}\pi_{j,v}(f_v),\qquad m=\prod_{v\in Y} b_v.$$

`HasPowerSum` asks for the same coefficients $d_j$ across all pairs realizing the local power trace identities with restricted covered averages and sector weights. The numbers $b_v$ are the covered multipliers in the local identities. The weight of each summand must be $mR_j$. For $m\ne 0$, if the weights selected by any predicate have sum $z$, the selected $R_j$ must have sum $z/m$.

`exists_powerSum` proves this property for sector models and compatible central characters under the stated quotient and measure hypotheses. When a restricted tuple with the given complement, central data and sector weights exists, use it as a reference for `exists_powerWeight` on each summand. Every other tuple in the definition agrees with it outside $Y$. Distribute the finite product and multiply the given convergent sum by $m^{-1}$. If there is no such tuple, zero coefficients satisfy the property vacuously. Thus the result transfers an existing sum and does not itself establish the existence of a test pair, nonvanishing of the coefficients, or a formula for their sizes.
