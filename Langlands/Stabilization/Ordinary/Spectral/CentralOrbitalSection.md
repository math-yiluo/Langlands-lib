# Lifting compact central orbital classes at selected heights

Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.2.2, pp. 957–958, use a compact lift in the
central averaging formulas following (1). The remark on p. 958
describes the projected height cutoffs. VIII.4.4, p. 975, introduces
the exceptional test condition before (1). The construction here gives
a section on orbital quotients for comparing the ordinary and central
calculations of local decay in Arthur, *A stable trace formula III*,
§4, proof of Lemma 4.3, pp. 56–57.

Use the notation of [CentralOrbitalProjection](CentralOrbitalProjection.md).
Suppose the central translates of the indices in $S$ cover all regular
indices. Let $q$ classify heights modulo translation by $Z$ and choose a
section $s$ of $q$. Write $m$ for the Haar volume of the kernel of height
on $Z$. For a compact central class $x$, `centralOrbitalSection` is
$$
  m^{-1}\sum_t x_{s(t)},
$$
where $x_b$ is the ordinary orbital class obtained by restricting the
equivariant extension of $x$ to height $b$. This uses $\omega^{-1}$
equivariance and the averaging integrand $\omega(z)f(zg)$.

`finite_centralSliceMap` proves that only finitely many terms can be
nonzero. A representative has support in the central translates of a
compact set, whose height image is finite by local constancy. Each
nonzero slice uses a coset meeting this image. Thus the sum is linear.
Under the closedness, centrality and compact height fibre hypotheses
of `centralOrbitalProjection`, $0<m<\infty$. At an index $i\in S$, the
average of a slice contributes $m x(i)$ precisely at $t=q(H(i))$ and
zero elsewhere. This proves `centralOrbitalSection_rightInverse`.

For [Epsilon.tests00](../../Local/EpsilonGerm.md) the condition used
here is eventual vanishing on regular indices near each specified
exceptional parameter. Choose representatives $r(i)\in S$ in the
central orbits of $i$. Suppose that at each ordinary exceptional
parameter the map $r$ tends, for the class filters, to a central
exceptional parameter. Then eventual vanishing pulls back along $r$.
The ordinary slice evaluates at $i$ as the product of the resulting
value with a character factor and a height indicator. This proves
`centralSliceMap_mem_tests00`. Closure under finite linear combinations
gives `centralOrbitalSection00` and `centralOrbitalProjection_section00`.
The filter hypothesis is explicit. Relating this germ condition to
vanishing of the singular orbital integrals in VIII.4.4 or to Arthur's
local Hecke subspace requires further identifications.
