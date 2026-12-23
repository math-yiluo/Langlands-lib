# Comparing Picard components of two models on a curve

Let \(X\) be a smooth proper geometrically connected curve over an
algebraically closed field. Let \(J\) and \(K\) be smooth affine commutative
group schemes on \(X\), both with geometrically connected fibres. Suppose
that a homomorphism \(i:J\to K\) becomes an isomorphism over a nonempty
open subscheme of \(X\).

`PicardModelComponentsStatement` asserts that extension of structure group
along \(i\) induces a bijection
\[
  \pi_0(\operatorname{Bun}_J(X))\longrightarrow
  \pi_0(\operatorname{Bun}_K(X)).
\]
Here `picardComponentsMap` acts on torsor classes modulo isomorphisms and
specializations within connected families. The statement concerns this
specific map, so it can transport a class represented by a modification
at a marked point.

The motivation is the neutral component calculation in Ngô Bảo Châu,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Proposition 4.10.3 (printed p. 72) and its use in §5.5 (pp. 98–99).
This is a derived comparison for the approach by the norm from the
normalized cameral cover. In that application \(J\) is the neutral
centralizer and \(K\) is the neutral open of a fixed group. A torus chart
identifies the two groups on the regular open. The fibre connectedness
assumption distinguishes this comparison from the inclusion of the neutral
centralizer into the full centralizer in Lemma 4.10.2.
