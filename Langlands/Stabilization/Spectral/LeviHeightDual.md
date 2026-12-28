# The height functional dual to a split Levi direction

`LeviHeightDualStatement` concerns a number field $F$, a connected reductive
$G$ with a standard parabolic family, and an index of that family giving a
parabolic $P$ and Levi $M$. Use the specified smooth structure at infinity
and a closed matrix embedding $\rho$ of $G$. Let $B$ denote
`weightedTangentPairing` on the tangent space of $G(F_\infty)$ at the identity,
$L$ the differential there of the inclusion from $M(F_\infty)$, and $p$ the
map from $M(F_\infty)$ to $P(\mathbb A_F)$ with trivial finite part.

Write $H_P$ for `characterLog` on $P(\mathbb A_F)$ and $\mathfrak a_P$ for
its real character dual. For each $v\in\mathfrak a_P$ there exist a smooth
one-parameter subgroup $c$ of $M(F_\infty)$ and a real linear form $\ell$ on
$\mathfrak a_P$ with the following properties.

* With trivial finite part, $c(t)$ lies in the canonical positive split centre
  of $M$. Its image $p(c(t))$ lies in the positive split component of $P$ and
  satisfies $H_P(p(c(t)))=t v$.
* For every smooth one-parameter subgroup $b$ of $M(F_\infty)$ and real $t$,
  $$\ell(H_P(p(b(t))))=t B(Lc'(0),Lb'(0)).$$

This is an intermediate identity for computing a parabolic height gradient
using the ambient trace form. Its origin is the positive split component
isomorphism in `standardPositiveLog` together with trace orthogonality of
split central directions to norm-one directions in the Levi. Restriction
identifies rational characters of $P$ with those of $M$, so character
logarithms of $P$ detect the directions needed for the pairing. The
statement allows arbitrary $v$, including zero, and asserts existence only.
