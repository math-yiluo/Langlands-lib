# Recovering full induction from an exchanged constituent

Consider the normalized induction of AGIKMS §§1.2–1.3 in the case of `Realized.inducing_cases` with two exchanged special Levi summands. Let $D=\pi(\epsilon)$, let $V$ be the chosen constituent, and suppose $D(V)=V^\perp$. Let $p$ be orthogonal projection to $V$ and $j$ the inclusion. The exponent on $V$ is $\xi$. Only the external twist $\nu$ is required to be invariant under reflection.

`Realized.exchange` is a linear equivalence from full sections for $\pi$ at $\nu$ to the model on **two independent charts** for the zero Levi restriction of $V$ at $\nu+\xi$. Its formulas are

$$
f(g)=pF(g),\qquad F(g)=j f(g)+D j f(g\epsilon).
$$

The second value records the complementary coordinate. Both formulas commute with left translation by the whole group, as expressed by `exchange_action` and the inverse formula `exchange_inverse`.

Indeed, $pj=1$ and $pDj=0$. The orthogonal remainder $x-jpx$ belongs to $D(V)$, so applying $pD$ to the remainder gives $x=jpx+Dj pDx$. This decomposition and the conjugation relation between $D$ and the special Levi action show that $p$ intertwines the special Levi. Thus projection preserves the smooth law on both charts, with the split action transferred to the exponent by `SplitAction.sections_eq`. For the inverse, the inclusion preserves the special Levi law and `leviReflection` applied to the other chart gives the second summand. Their sum satisfies $F(g\epsilon)=D F(g)$ since both involutions square to the identity. The two projection identities and the orthogonal decomposition give the inverse laws.
