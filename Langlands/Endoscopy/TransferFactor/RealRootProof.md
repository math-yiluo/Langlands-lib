# Proof of the real elliptic comparison

`Langlands.Endoscopy.TransferFactor.realRootComparison` proves
`RealRootComparisonStatement`. It implements the connected product
calculation of Kaletha–Mezo, arXiv:2605.06922v1, §6.10, Lemma 6.10.2,
pp. 75–77, for the factors $\Delta_{II}$ and $\Delta_{IV}$ of
Langlands–Shelstad (1987), §§3.3 and 3.6, on the side of $G$ and on the
side of $H$. The character on a selected root is the inverse of the
complex phase. The absolute value on the base field is the usual real one.

## Orbit product

`RealRoot.orbit_product` treats a subset $S$ of the roots closed under
negation. Map each root with $a_\alpha=i$ to its Galois orbit. The other
roots have $a_\beta=-i$ and conjugation carries each to its negative, so
the map is onto. If an automorphism carries one selected root to another,
equivariance of $a$ forces it to fix $i$. Only the identity does. The
resulting bijection reindexes the product, using
`chiValue_rootArgument_galois` to change representatives. Regularity makes
the argument $(\alpha(\gamma)-1)/a_\alpha$ nonzero, so evaluating the
extended character gives exactly the inverse phase in
`Real.EllipticDiscriminant.deltaII`.

`RealRoot.deltaII_ratio` applies this argument to the difference $R\setminus R_H$,
which is closed under negation. The selected subset of the difference is
the difference of the selected subsets. The finite product identity for a
set difference gives the ratio. The denominator is nonzero: by
`deltaII_eq` it is the inverse of $i^{\#z}D/\|D\|$ with
$D=\prod(1-z)$ over the selected roots, and regularity makes $D$ nonzero
(`RealRoot.denominator_ne`, `RealRoot.deltaII_ne`).

## Weyl discriminants

`RealRoot.product_paired` splits the product $\prod(\alpha(\gamma)-1)$
over a root set closed under negation into the two signs of $a_\alpha$.
It reindexes the negative part by negation and uses rationality of the
point to conjugate its root values. The two signs from replacing $z-1$ by
$1-z$ cancel in each pair, so the result is $D\overline D$.
`RealRoot.weyl_eq` descends this to $\|D\|^2$ over $\mathbb R$, and the
positive square root yields $\|D\|$.

For the endoscopic side, `RealRoot.weyl_transport` uses base change of the
given torus isomorphism. It gives inverse bijections between the
transported root set $R_H$ and the roots of $T_H$ in $H$; the hypothesis
on $f^{-1}$ makes the map onto the roots of $H$. Evaluation of the
pulled-back character at $\gamma_H$ agrees with evaluation at $f(\gamma_H)$
by functoriality of the rational base change point
(`RealRoot.rootValue_image`). Thus the discriminant of $H$ at $\gamma_H$
equals the one of $R_H$ at $f(\gamma_H)$, and the same calculation applies.

## Phase

`RealRoot.agrees_of_ratios` proves the four parts of `RealRoot.Agrees`
for the two ratios. `deltaIV_mul_star` identifies $\|D\|$ with
$\sqrt{|D\overline D|}$, and the ratio of norms is positive because both
$D$ are nonzero. `Real.EllipticDiscriminant.ratio` expresses each
connected $\Delta_{IV}/\Delta_{II}$ as $i^{\#z}D$. The given two parity
equations and $i^2=-1$ simplify the remaining powers of $i$ after division
and multiplication by $i^{d_H}/i^{d_G}$ (`RealRoot.phase_identity`). This
gives the asserted sign.

The theorem rewrites `deltaIIOf` by `RealRoot.deltaII_ratio` and
`deltaIVOf` by `RealRoot.weyl_transport` and `RealRoot.weyl_eq` on both
root sets, and concludes with `RealRoot.agrees_of_ratios`.
