# Compatible actions on the original and covering Lie algebras

This module compares the quotient measures and Lie integrals of
Waldspurger §4.4 under the action used in §5.4. Let $i:H\to G$ be the
map from the cover, and let $p$ satisfy `IsCoverLieProjection`.
`CoverLieMotion` consists of compatible automorphisms $\alpha,\beta$
of the rational groups and equivariant Lie algebra automorphisms
$\psi,\phi$ respecting $di$. They preserve the original level and
the covering lattice, respectively.

`IsCoverLieProjection.fixes` shows that $Y$ and $di(pY)$ have the same
stabilizer in $G(F)$. Their difference is central, so its translates
project to zero. Injectivity of $p$ on each rational orbit then gives
the assertion.

Take two charts with representatives $a,a'$ and vectors $Y,Y'$.
Suppose the projected vectors $X=p(a^{-1}\cdot Y)$ and
$X'=p((a')^{-1}\cdot Y')$ satisfy $X'=b\cdot\phi(X)$.
The covering change of variables is $h\mapsto b\beta(h)$. In the
original group set $l=a'i(b)\alpha(a)^{-1}$. The stabilizer formula
proves that $g\mapsto l\alpha(g)$ descends to the original quotients.
The two changes of variables commute with the charts.

`haar` uses preservation of the original level to fix the Haar
scalar. With the original group connected reductive and its two
stabilizers normalized by largest compact subgroups, `preserves`
applies the quotient chart comparison to both normalized covering
measures. This uses the given stabilizer identifications of the
charts.

Finally `integral` compares discriminant-normalized integrals for
weights agreeing under the covering change of variables. The rational
correction cancels in the orbit test, the lattice is preserved by
$\phi$, and both rational conjugation and Lie algebra automorphisms
preserve the discriminant.
