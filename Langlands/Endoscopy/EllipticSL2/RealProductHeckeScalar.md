# When the complementary Hecke product is independent of the lift

Let \(K\) be a number field, \(d\in K\), and \(\psi\) a Hecke character of
\(K\). Fix a nonempty finite family \(r\) of distinct real places at each
of which \(d\) is nonsquare. Write \(\rho_i\) for `heckeReal ψ r d i`,
the corresponding local character pulled back by the quadratic norm.
For a unit \(x\) of \(K[\sqrt d]\), let \(C(x)\) denote `heckeComplement ψ r x`,
the product on the norm at all finite and all unselected infinite places.

`heckeComplement_fibre_iff` proves that for any one fixed \(x\),
\[
 \bigl(\forall y,\ y/\bar y=x/\bar x\ \Longrightarrow C(y)=C(x)\bigr)
 \quad\Longleftrightarrow\quad \forall i,\ \rho_i=1 .
\]
In this case \(C\) is identically one. The condition concerns the pullbacks
and allows a nontrivial character of the base field at a real place, for
example a sign character.

In fact `heckeComplement_window_iff` tests only \(C(a)=1\) for scalars
\(a\in K^\times\) whose images `finiteScalars S a` lie in \(W\).
Here \(S\) is any finite set of finite places and \(W\) is a neighbourhood
of any tuple in the product of their completions. Taking \(W\) to be the
whole space gives `heckeComplement_scalar_iff`.

## Derivation

These are internal consequences of `hecke_product`, `dense_mixed` and
`real_norm_range`. The product formula writes \(C\) as the inverse product
of the selected \(\rho_i\) on the extensions of \(x\), so \(C\) is
multiplicative. For a scalar \(a\), base change identifies the selected
product with `heckeScalarProduct` at `realScalars r a`,
\[
 P(t)=\prod_i \rho_i(t_i), \qquad t\in\prod_i\mathbb R^\times,
\]
using the scalar inclusions. The real unit groups form an open subspace of
the product of real lines. Mixed weak approximation there and in \(W\)
gives `dense_realScalars`. A nonzero real coordinate ensures that the
approximating global element is nonzero.

The local smoothness result `smoothHeckeReal` gives continuity of \(P\).
Equality to one on the constrained scalars thus extends to the whole real
product. Varying one coordinate at a time gives triviality of the
restriction of each \(\rho_i\) to real scalars. Every local norm is positive,
hence the square of a real unit and itself a scalar norm. This proves
`heckeReal_scalar_iff`. Finally \(xa\) has the same Hilbert image as \(x\),
so constancy on that fibre implies \(C(a)=1\) by cancellation. The converse
follows from `heckeComplement_trivial`.
