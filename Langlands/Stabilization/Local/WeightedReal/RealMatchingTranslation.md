# Central translation of the matching image

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.1 (7), pp. 496–497, use central translation on the
transferred generators of p. 492. `RealMatchingTranslationStatement`
is the corresponding calculation on the relation `RealDualMatches`.
It uses `Transfer.Archimedean.OrbitalStatement` from Endoscopy for the
real invariant test quotients.

For a central point $z$ write $P_z f(x)=f(zx)$.
`RealTranslationInvariant` means that each $\xi$ in the indicated
subspace has a translate in that subspace with values
$\xi'([f])=\xi([P_z f])$. Thus the support moves forward by $z$.

Use smooth source and auxiliary charts with the full stabilizer measures
of $D$ and $S$. If the measures are compatible and there are no rational
matching pairs, the geometric matching image of any subspace is zero.
Indeed, every compact source test then matches the zero test.

For a source central point $z$ and an auxiliary central point $w$, assume
that the projection of $w$ is the geometric norm of $z$
(`Transfer.CentralNorm.Linked`). Require that each translation match the
full stabilizer Haar measures by the identity (`Aligned`) and that the
ratios of the coefficients $b$ be unchanged on simultaneous translates
of pairs. There is a unique scalar $a\in\mathbb C^\times$ satisfying
`ArchIntegrals.Central.Compatible` with $a=1$ if the pair set is empty.
In particular the rows and loci translate, and
$$
b(wy,zp)=a\,b(y,p)
$$
on matching pairs. The source and stable sums use the raw orbital
integrals of `Matches`, with the source to target discriminant ratio
in `rawFactor`. Translation preserves this ratio.

If $(\xi,\delta)$ satisfy `RealDualMatches` and $\delta$ is geometric,
then $(P_z^*\xi,a^{-1}P_w^*\delta)$ satisfy it as well. Here the
transposes are specified by their values on all compact tests. The
inverse occurs because the corrected matching test upstairs is
$a^{-1}P_w g$. Consequently, invariance of $M$ under $P_w^*$ implies
invariance of `realMatchingImage` under $P_z^*$. This uses preservation
of the regular stable sum kernel upstairs.

The calculation is uniform in $b$. It leaves open the existence of
linked rational lifts, the verification of the ratio identity for
endoscopic factors, and the existence of matching tests for arbitrary
source tests.
