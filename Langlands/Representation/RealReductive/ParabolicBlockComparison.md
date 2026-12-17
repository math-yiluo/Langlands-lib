# Comparing a translated induction through its inducing coefficient

Let $P$ be a real parabolic pair in a real reductive group $G$ of inner
type. Suppose $W,Z$ are modules for the parabolic pair. The condition
`IsolatedCoefficientSubquotient W Z χ` asks for a parabolic subquotient
$W\xleftarrow{j} U\xrightarrow{q} Z$ with $j$ injective and $q$ surjective.
It imposes two conditions on a parabolic map $f:X\to W$ from the restriction
of any ambient pair module $X$ supported at generalized central character
$\chi$. Its image must lie in $j(U)$, and if its image lies in $j(\ker q)$
then $f=0$. All three coefficient modules and the test module have carriers
in the same universe.

These conditions arise from applying the universal property of parabolic
coinduction twice. Suppose the coinductions $V$ of $W$ and $Y$ of $Z$ are
admissible and $Y$ is supported at $\chi$. Write $c:V\to W$ and $d:Y\to Z$
for the counits. The first condition factors $c$ restricted to $V_\chi$ as
$j b$, with $b$ equivariant for the parabolic by injectivity of $j$.
The counit property of $d$ lifts $qb$ to an ambient intertwiner
$g:V_\chi\to Y$. The kernel of $g$ is itself supported at $\chi$, since
it embeds into $V_\chi$. Its image under $c$ lies in $j(\ker q)$, so the
second condition kills this image. By uniqueness for the counit $c$, the
kernel inclusion is zero. Thus $g$ is injective.

`IsolatedCoefficientSubquotient.coinduced_equivalent` uses
`realParabolicCoinductionSubquotient` to see that $Y$ occurs as a
subquotient of $V$. The criterion in `CentralBlockSubquotient` then makes
$g$ an equivalence. Here the common carrier universe is `max u w` with
`u` the universe of the ambient real algebra.

`translation_normalizedInduction_of_isolatedCoefficient` specializes this
argument to two admissible inducing representations $\sigma,\tau$ with
parameters $\nu,\mu$ and a finite-dimensional ambient module $F$. It takes
$W$ to be the coefficient for $(\sigma,\nu)$ tensored with the restriction
of $F$, and $Z$ the coefficient for $(\tau,\mu)$. The result identifies
$(I_P(\sigma,\nu)\otimes F)_\chi$ with $I_P(\tau,\mu)$ on Harish-Chandra
modules under the image conditions and the support assumption on the latter
induction. This follows from `realParabolicInductionAdjoint`,
`coinductionTensor` and admissibility of normalized induction and finite
tensor products. This specialization uses `max u v w` for the coefficient
and tensor factor universes, with `v` the group universe.
