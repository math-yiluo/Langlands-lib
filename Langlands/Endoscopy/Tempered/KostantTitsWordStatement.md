# Tits representatives in the Kostant correction

`Langlands.Endoscopy.Tempered.KostantTitsWordStatement` compares the word
in the Kostant correction with the pinned representatives used to define
the splitting invariant. This is a compatibility lemma for the change of
splitting in AGIKMS, Appendix D, Lemma D.3.1, pp. 185–188, and the Kostant
section calculation of Kottwitz, *Transfer factors for Lie algebras*,
§§5.5–5.9, pp. 136–137.

Let $q$ be a split pinning of an affine group scheme over a field $K$.
Keep the torus, root datum and base fixed. Suppose the pinning $p$ has
simple root vectors $X^p_a=c_a X^q_a$ for integers $c_a$ whose images are
units in $K$. Take `KostantRootMaps p c` with positive and negative root
maps $x_a,y_a$. In particular their normalization is
$c_a\,d x_a(1)=X^p_a$, and they satisfy the rank-one root cell relation.

For each reduced word $L$ for $w$, there is a point $n$ satisfying
`IsTitsElement q w n` whose pullback along `ringTestSelfIso K` is
$$
\prod_{a\text{ in }L} x_a(1)y_a(-1)x_a(1)
$$
in list order. The isomorphism identifies the two test objects for
$K$-points. The conclusion concerns the word alone. The torus factor
`cartanCorrection` is separate. Although the intended $c$ comes from
the principal expansion, the statement needs only invertibility and
the given rescaling. It assumes the root maps and makes no assertion
of independence of the reduced word.
