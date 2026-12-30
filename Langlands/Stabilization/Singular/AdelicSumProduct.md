# Expansion of products of local class sums

`AdelicSumProductStatement` isolates the summation step in the passage to equation (9.3.1) of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), p. 393. The proof of Proposition 8.2, pp. 390–391, reduces the fixed-class finiteness problem to finitely many local choices by fixing the components of a representative away from finitely many places. Here `AdelicClassProductStatement` supplies the restricted product description, and finite local support and the good-place values are hypotheses on complex coefficients. Identifying them with signed local orbital terms and identifying the resulting product with a globally normalized orbital term require separate comparisons.

Let $F$ be a number field and $G$ affine and locally of finite type over $F$. Take a `SemisimpleDatum` with connected reductive inner forms $J,G$, represented derived groups, the one for $G$ simply connected, and a section of $J$ with represented connected reductive centralizer and represented inverse image in the derived group. Let $a$ be an adelic conjugacy class in the transported geometric class. Write $b_v$ for `classAt b v` for each adelic class $b$ in this locus.

For each place $v$, suppose $w_v$ is a finitely supported complex function on the ordinary conjugacy classes in $G(F_v)$ supported on the classes satisfying `MatchesAt`. Outside a finite set $S$ require $w_v(a_v)=1$ and $w_v(c)=0$ for $c\ne a_v$. Set
$$
T(b)=\prod_v w_v(b_v),\qquad U_v=\sum_c w_v(c).
$$
Each product defining $T(b)$ has only finitely many factors different from one and converges. It is nonzero exactly when every factor is nonzero. The function $T$ has finite support, $U_v=1$ outside $S$, and
$$
\sum_b T(b)=\prod_v U_v.
$$
Both sides use finite support operations in Lean. The assertion also gives `HasSum` of $T$ to the right side and `HasProd` of $U$ to the left side, including the case of vanishing factors.
