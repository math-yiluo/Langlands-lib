# Rank on a support category and the square on irreducibles

In the rational setting of AGIKMS, Appendix B.1–B.2, `rationalAubertSupport_rank` places the support category for $I$ inside the rank category for $|I|$. For each irreducible subquotient, choose a cuspidal series indexed by $K$. The subquotient lies in the support categories at both $I$ and $K$. Uniqueness of cuspidal support up to association gives an association of these sets, hence equality of their sizes.

Write $F$ for the terminal quotient functor of rank $|I|$ and $D$ for the assembled connected Aubert functor. Sharp support retention shows that $F$ preserves the support category at $I$. On this category the comparison $D X\simeq F X$ transfers finite length from $D X$ to $F X$ when $X$ has finite length. Thus `rationalAubertRankFunctor_finite_rank` gives both finite length and the rank condition needed to apply Jacquet restriction at the next stage of the opposite parabolic comparison of Theorem B.2.3(5).

For $X$ in the cuspidal series at $I$, `rationalAubertSquareIso` composes the following isomorphisms.
$$
D(D X)\simeq D(F X)\simeq F(F X)\simeq X.
$$
The first applies $D$ to the comparison. The second uses the comparison on $F X$, justified by support retention. The last is chosen from sharp involutivity on the series. Every irreducible representation belongs to some cuspidal series, giving `rationalAubertSquare_of_irreducible`. This gives an isomorphism for each such object without asserting naturality of the chosen square isomorphisms.
