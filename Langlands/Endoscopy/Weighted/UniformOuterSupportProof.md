# Proof of uniform support modulo the neutral centralizer

`Langlands.Endoscopy.Weighted.Unramified.uniformOuterSupport` proves
[`UniformOuterSupportStatement`](UniformOuterSupport.md):

```lean
theorem uniformOuterSupport : UniformOuterSupportStatement.{u}
```

The argument is the theorem `uniformOuterSupport_of`, which derives the
statement from three results:

- `TwistRecurrenceStatement` ([TwistRecurrence](TwistRecurrence.md)), a
  separable recurrence for the iterates of $\operatorname{Int}(s)\theta$ in
  a matrix representation;
- `TwistLinearizationStatement` ([TwistLinearization](TwistLinearization.md)),
  a proper linear realization of the twist with a semisimple conjugating
  matrix;
- `CentralizerBoundStatement`, the second half of
  `SemisimpleRecoveryStatement` ([SemisimpleRecovery](SemisimpleRecovery.md)),
  the uniform bound for a proper equivariant chart into a finite algebra.

The final theorem applies `uniformOuterSupport_of` to the proofs
`twistRecurrence` ([TwistRecurrenceProof](TwistRecurrenceProof.md)),
`twistLinearization` ([TwistLinearizationProof](TwistLinearizationProof.md))
and `centralizerBound` ([SemisimpleRecoveryProof](SemisimpleRecoveryProof.md))
of these statements, all at the single universe `u`. This is the route described on the statement page, following
the centralizer descent of Arthur, *The local behaviour of weighted orbital
integrals*, §6, and the deformation of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.1.5.

## Conventions in the rational chart

Let $F$, $G$, $\theta$, $s$ and the `SemisimpleModel` $m$ be as in the
statement, and write $\theta'$ for `rationalPoints.mapEquiv θ` and
$\sigma$ for `rationalPoints.mapEquiv (adjointAt θ s)`. In the twisted
space `rationalTwist θ` the conjugation is
$\mathrm{conj}(g,x)=g^{-1}x\,\theta'(g)$ (`rationalTwist_conj_eq`, true by
definition), and
$$\sigma(g)=s\,\theta'(g)\,s^{-1}$$
(`mapEquiv_adjointAt_apply`), since `adjointAt θ s` is $\theta$ followed by
the inner automorphism of $s$ (`comp_innerIso_hom`). An element $v$
centralizes $s$, that is $v^{-1}s\,\theta'(v)=s$, if and only if
$\sigma(v)=v$; only the forward implication is used.

## The linear chart

`affineLinearEmbeddingStatement` gives a matrix representation
$\rho$ of $G$ that is a closed subgroup, and
`MatrixRepresentation.isClosedEmbedding_rationalMatrix` shows that
$\rho\colon G(F)\to\mathrm{GL}_N(F)$ is a closed embedding for the
topology of rational points. The point map $\sigma$ is continuous
(`continuous_rationalPoints_map`).

`TwistRecurrenceStatement`, applied with the hypothesis
`m.semisimple : TwistedSemisimple θ s`, gives a monic separable
polynomial $q$ with $q(0)\neq0$, $q(1)=0$ and
$\sum_i q_i\,\rho(\sigma^i(g))=0$ for all $g\in G(F)$.
`TwistLinearizationStatement`, applied to $\sigma$, $\rho$ and $q$, gives
$M>0$, a homomorphism $\tau\colon G(F)\to\mathrm{GL}_M(F)$ and
$S\in\mathrm{GL}_M(F)$ such that $g\mapsto\tau(g)$ is proper into the
matrix algebra $A=M_M(F)$, left multiplication by $S$ on $A$ is
semisimple, and $\tau(\sigma(g))=S\,\tau(g)\,S^{-1}$.

The chart is
$$i\colon G(F)\to A,\qquad i(x)=\tau(xs^{-1})\,S.$$

- **Properness.** $i$ is the composite of the homeomorphism
  $x\mapsto xs^{-1}$ of $G(F)$, the proper map $\tau$ and the
  homeomorphism $X\mapsto XS$ of $A$, whose inverse is $X\mapsto XS^{-1}$.
- **Equivariance.** From $S\tau(g)=\tau(\sigma(g))S$ and
  $\sigma(g)=s\theta'(g)s^{-1}$,
  $$\tau(g)^{-1}\,i(x)\,\tau(g)
    =\tau\bigl(g^{-1}xs^{-1}\sigma(g)\bigr)S
    =\tau\bigl(g^{-1}x\theta'(g)s^{-1}\bigr)S
    =i\bigl(\mathrm{conj}(g,x)\bigr).$$
- **Values.** $i(s)=S$ and $i(vs)=\tau(v)S$. If $v$ centralizes $s$, then
  $S\tau(v)=\tau(\sigma(v))S=\tau(v)S$, so $S$ commutes with $\tau(v)$ and
  with $i(vs)$.

The algebra $A$ carries the product topology of `Mathlib`'s matrix
instance, which is its module topology over $F$
(`IsModuleTopology.instPi`).

## Nilpotence at the limiting point

`isNilpotent_sub_one_of_one_mem_closure` proves, for any group $H$ with a
topology, homomorphism $\tau\colon H\to\mathrm{GL}_M(F)$ whose matrix
entries are continuous, over a field $F$ with a Hausdorff ring topology,
and $u\in H$ whose conjugacy class
$\{g^{-1}ug\}$ has $1$ in its closure, that $\tau(u)-1$ is nilpotent. Each
coefficient of the characteristic polynomial of $\tau(g)-1$ is a
continuous function of $g$ (`BaseChange.continuous_matrix_charpoly_coeff`).
It is constant on the conjugacy class of $u$, because
$\tau(g^{-1}ug)-1=\tau(g)^{-1}(\tau(u)-1)\tau(g)$
(`Matrix.charpoly_units_conj'`). The set where it takes its value at $u$
is closed and so contains $1$. Hence $\tau(u)-1$ has the characteristic
polynomial $X^M$ of the zero matrix, and the Cayley–Hamilton theorem
(`Matrix.aeval_self_charpoly`) gives $(\tau(u)-1)^M=0$.

The topology of $F$ is Hausdorff by `BruhatTits.localField_t2Space`, and
$\tau$ is continuous since a proper map is continuous. Then
$$i(us)-i(s)=(\tau(u)-1)\,S$$
is the product of a nilpotent matrix and a matrix commuting with it,
hence nilpotent (`Commute.isNilpotent_mul_right`).

## The uniform bound

Put $H$ = `neutralPoints m.i`. The theorem `schemeCentralizer`, applied
to `m.represents`, gives $H\le$ `(rationalTwist θ).centralizer s`, and
`semisimpleOrbitProper` shows that the orbit map
$H\backslash G(F)\to G(F)$, $Hg\mapsto\mathrm{conj}(g,s)$, is proper.
`CentralizerBoundStatement` applies to the twisted space
`rationalTwist θ`, the base point $s$, the point $p=us$, the chart $i$ and
the homomorphism $\tau$. Its algebra hypotheses are those verified above:
left multiplication by $i(s)=S$ is semisimple, $i(s)$ commutes with
$i(us)$ because $u$ centralizes $s$, and $i(us)-i(s)$ is nilpotent. For
the given compact $K$ it yields a compact $T\subseteq H\backslash G(F)$
such that for every $x$ near $us$ with $i(x)$ commuting with $S$,
$\mathrm{conj}(g,x)\in K$ implies $Hg\in T$.

Finally, $v\mapsto vs$ is continuous and sends $u$ to $us$, so the
neighbourhood of $us$ pulls back to a neighbourhood of $u$. For $v$ in it
that centralize $s$, the element $i(vs)$ commutes with $S$, as shown
above, and the conclusion applies to $x=vs$. This is the assertion of
`UniformOuterSupportStatement`. Only `CentralizerBoundStatement` is used
from `SemisimpleRecoveryStatement`; the closure hypothesis on $u$ enters
only through the nilpotence of $\tau(u)-1$.
