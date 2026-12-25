# Twisted normalizers are translates

`parabolicSpaces` proves [the parabolic and Levi chart statement](Parabolic.md)
of Mœglin–Waldspurger I.3.1. Work in a rational chart with origin action
$\theta$. For $z\in G(F)$ put $\alpha_z=\operatorname{Int}(z)\theta$.

For a subgroup represented by a monomorphism $j:H\to G$, the twisted
normalizer condition at $z$ says that $\alpha_z$ preserves the image functor
of $j$. Since $\alpha_z$ is invertible, $j$ and $\alpha_z j$ represent
the same functor. The isomorphism between the two representatives gives the
restriction of $\alpha_z$ to $H$. Applying this to $P$ and $M$, then cancelling
the inclusion $P\to G$, identifies rational points of the simultaneous
normalizer with the possible origins in `origin_iff`.

Suppose we start with a point $p$ of the parabolic space over $F$. Transport
the Levi by the restriction of $\alpha_p$ to $P$.
[Rational Levi conjugacy](../../GroupScheme/Rational/RationalLeviConjugacyProof.md)
gives $u\in R_u(P)(F)$ taking this transported Levi back to the original one.
Thus $up$ gives an origin for the pair.

Fix any such origin $z$. On a test scheme $T$, write $p=qz$ with $z$ pulled
back from the base. On every further test, the twisted action of $p$ is the
action of $\alpha_z$ followed by conjugation by $q$. Bijectivity of the first
action converts each twisted condition into ordinary normalization by $q$.
The [parabolic normalizer theorem](../../GroupScheme/Rational/ParabolicNormalizerProof.md)
gives $q\in P(T)$. In the simultaneous case one can now test normalization
of $M$ inside $P$ by cancelling $P\to G$. The
[normalizer theorem for a Levi complement](../../GroupScheme/RelativeLevi/FieldNormalizer.md)
then gives $q\in M(T)$. Conversely each subgroup normalizes itself.

These equivalences make $x\mapsto j(x)z$ a bijection onto each space,
natural under pullback. The restriction relation
$j\beta(h)=z\theta(j(h))z^{-1}$ supplies the right action identity, and
left equivariance follows by multiplication. For the identity twist, choose
the identity origin and both identity restrictions. The two translates
reduce to the original subgroups on every test.
