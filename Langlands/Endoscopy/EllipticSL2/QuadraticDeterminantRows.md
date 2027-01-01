# Adelic determinant totals and mixed regular transfer rows

Fix a quadratic extension $E/K$ with presentation $d=(p\,E).d$, a trace index and adelic orbital data for $\mathrm{SL}_2$. Choose finitely many distinct real places $r$ and a finite set $S$ of finite places with nonsquare local radicands at every selected place. Use real additive and splitting parameters $a,t$ in $\mathbb R^\times$, real measures on the group and torus, finite normalizations $N$, and finite orbit data $O$ compatible with them as in `QuadraticDeterminantOrbits`. Write $P=\mathrm{places}(r,O)$. A row $v$ is a regular rational torus point with finite coordinates in $W$. The map `point` forgets the window condition.

## From entries to a signed total

Write $e_v(x,b)$ for `entry` at this point, where $x$ is a complementary determinant class in `P.away` and $b$ selects one of the two orbits at each chosen place. Let $o_{v,i}(y,b_i)$ denote the corresponding integral from `orbits` for a pure mixed test $y$, $m_v$ the unit `multiplier`, and $R_v(y)$ the mixed regular transfer `Mixed.groupRows`. Assume compact support of the adelic group test $f$. Given a finite expansion at each $x$,
$$
e_v(x,b)=\sum_{j\in J_x}c_{xj}\prod_i o_{v,i}(y_{xj},b_i),
$$
`total_groupRows` gives
$$
m_v\,\mathrm{total}(M,f,\mathrm{true},E,\mathrm{point}(v))
=\sum_x' \mathrm{weight}(\mathrm{true},x)\sum_{j\in J_x} c_{xj}R_v(y_{xj}).
$$
The proof uses `total_expansion` from `QuadraticDeterminantMatching` to sum the entries with their signs. It moves the common scalar through the sums and applies `groupRows_eq` to each product of differences. The compact support assumption gives the needed finite support of orbital values. These calculations require no Haar assumption on the real measures.

## A common complementary factor

`localEntry` forms the finite linear combination of the products of local integrals with coefficients $l$. For $c$ on `P.away`, `P.outside c` is the sum $\sum_x'\mathrm{weight}(\mathrm{true},x)c(x)$, using Lean's `tsum` convention. If $e_v(x,b)=c(x)\,\mathrm{localEntry}_v(l,b)$, then `total_linearCombination` yields the product of `P.outside c` and $R_v(l)$. The proof takes $J_x$ to be the support of $l$ and factors the common row out of the outer sum.

`Factors` requires this entry factorization for every $v$, with coefficients $C_v$ allowed to depend on $v$. It also requires that the torus evaluation of $h$ at `point v`, multiplied by $m_v$, equal `P.outside` of $C_v$ times the mixed torus row on the finite combination $q$. Both factorizations are hypotheses. In particular the second one specifies the normalizations on the torus side.

`Factors.eq_iff` cancels the unit $m_v$. The adelic torus evaluation equals the signed total at $v$ precisely when the complementary factor vanishes or the mixed group and torus rows agree there. Thus `Factors.matches_of_agreement` gives the adelic equality from `Mixed.RegularAgreement` even at zeros. If all complementary factors are nonzero, `Factors.matches_iff` gives the converse by function extensionality. For an open $W$, a nonempty real family and real Haar group measures with the Borel measurable space, `Factors.matches_iff_value` uses `Mixed.regularAgreement_iff_value` to identify these equalities with equality of transferred and prescribed local evaluations on the entire window, including tuples with singular coordinates.
