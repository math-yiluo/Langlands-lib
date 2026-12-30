# Fibres, products and boundedness of matching cocycles

Use the [matching relation](FiniteMatch.md) over a finite Galois splitting
field $K/F$, with $T$ affine. `Matches.eq_iff` identifies equality of two
matched characters with conjugacy of the corresponding cocycles. In fact,
extend the first character to $\varphi$ on $T(K)$. The two cocycles then
have equal characters precisely when both are conjugate to $Z_\varphi$.
Similarly `Matches.mul_eq` computes the character matched to a product by
multiplying two extensions and their conjugating elements.

Since $\ker q$ acts trivially on the dual, conjugation does not change
values on that subgroup. By the [norm formula](FiniteFactorCharacter.md),
`Matches.kernel` gives, for $n\in\ker q$ and $\nu\in X_*(T_K)$,
$$
 z(n)(\nu)=\chi\big(N_{K/F}(\nu(r(n)))\big).
$$

`bounded_iff_kernel` tests boundedness of $z$ by unitarity of the
left-hand side for all $n$ and $\nu$. The restriction is a cocycle for
the [trivial projection](TrivialProjection.md), and every geometric
cocharacter comes from $K$. If the restriction takes values in a compact
set, writing $w=n s(q(w))$ shows that finitely many translates of this
set cover the image of $z$.

When $r$ is surjective, `Matches.bounded_iff` thus identifies boundedness
with unitarity of $\chi$. Indeed, for bounded $z$, the formula gives
unitarity on norms of cocharacter values. By [tensor evaluation](FiniteTensorPoints.md)
and induction on sums of pure tensors, this holds on norms of arbitrary
points of $T(K)$. Applying it to the scalar extension of $x\in T(F)$
gives $|\chi(x)|^{[K:F]}=1$, hence $|\chi(x)|=1$. The converse follows
immediately from the formula.
