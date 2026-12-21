# Orthogonality between different support sizes

Write $F_t$ for the terminal cokernel in degree $r-t$ on the rational point group of a connected reductive group. The functor `rationalAubertRankDual` sends $Y$ to the smooth contragredient of $F_t Y$. Here $r$ is the number of simple relative roots.

If $X$ is in the support category indexed by $J$ and $|I|<|J|$, then $F_{|I|}X=0$. Indeed no subset of size $|I|$ can contain a subset associated to $J$, since association preserves size. Jacquet vanishing and the terminal quotient criterion give the claim.

For $X$ of finite length supported at $I$ and any $Y$ supported at $J$, `rationalAubertRankDual_orthogonal` proves
$$
\operatorname{Hom}_G(X,(F_{|J|} Y)^\vee)=0 \qquad (|I|\ne |J|).
$$
If $|J|<|I|$, transpose by the terminal adjunction and use the preceding vanishing on $X$. If $|I|<|J|$, reduce the first argument to an irreducible subquotient $\pi$. Its cuspidal series has an index $K$ associated to $I$. Double sharp identifies $\pi$ with $F_{|K|}^2\pi$. Reverse the pairing and transpose at size $|K|$. The resulting form vanishes because $F_{|J|}Y$ is still supported at $J$, so $F_{|K|}$ kills it.

This is an intermediate deduction for the induction comparison of AGIKMS, Appendix B, Theorem B.2.3(5). It uses double sharp only for irreducibles.
