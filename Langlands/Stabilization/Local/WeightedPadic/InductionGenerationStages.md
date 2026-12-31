# Induction in stages for rational twisted trace families

`Generation.inStages` proves `Generation.InStages` from `InductionGenerationInputs`.
The argument adapts the section evaluation in `TwistedStagesProof` to a varying
outer parameter and the scalar allowed by `FromSeries`.

Write $L$ for the chart from $M$ into $X$ and $Q$ for the chart from $N$ into
$M$. Denote their height coordinates by $e$ and $d$. Let $\pi$ be the pair on
$M$ and $\tau$ the inner inducing pair on $N$. For $s$ on the outer parameter
torus, the trace identity proved here is

$$
  T_{L,\pi}(s) = c\,\mathrm{phase}\big(e(H_M(j_Q(1))),s\big)\,T_{P,\tau}(r(s)).
$$

Here $c$ is the scalar of the given presentation of $\pi$, and $r$ is dual to
`projectLinear Q d e`. The translation in `Pullback` is zero.

## Charts and normalization

`Stages.composite` chooses a maximal split torus of the ambient group. The
semistandard compact for this torus supplies an Iwasawa factorization for every
candidate chart. Thus `compositeSourceLevi` gives a measured composite $P$
with $j_P=j_L\circ j_Q$ and radical $U_L i_L(U_Q)$. We keep the group $N$,
its character data, lattice, coordinates, and the original irreducible inducing
pair $\tau$. The Lie dimension equality follows by definition. The direct
action and its compact realization come from `twistedInduction`.

Let $a_L(m,s)$ denote `inducingFactor L e s m`, and use analogous notation
for $Q$ and $P$. `compositeRadical` gives the product of twisted roots and
constancy of the outer root on $U_Q$. Applying `StageNormalization.of_roots`
at zero gives the ordinary factor identities there. Fullness of the inner
lattice supplies $r$ by `existsUnique_dualProjection`. The height is additive,
vanishes on $U_Q$, and restricts along $i_Q$ by the Levi height projection.
Consequently `Stages.factors` proves multiplicativity of $a_L(-,s)$ and

$$
  a_L(i_Q(n)u,s)\,a_Q(n,0)=a_P(n,r(s)) \qquad (u\in U_Q).
$$

## Evaluation and the twisted origin

Compose the equivalence in `FromSeries` with the inner section realization at
zero to get $B$. Ordinary translation acts on $B$ by right translation.
`Stages.evaluate` sends an outer section $f$ at $s$ to
$g(x)=B(f(x))(1)$. The radical product and the factor identity give the
required left covariance at $r(s)$. Evaluating at $i_L(m)x$ recovers

$$
  B(f(x))(m)=a_L(m,s)^{-1}g(i_L(m)x).
$$

This gives injectivity. Conversely the right side is an inner section by
the same factor identity. Applying $B^{-1}$ gives the outer section. Its
covariance uses normalization of $U_L$ by $i_L(M)$ and left $U_L$-invariance
of $g$. An open subgroup fixing the direct section on the right exists by
smoothness of the direct action. It fixes the displayed function of $x$ for
every $m$, giving local constancy of the reconstructed section.

Transport evaluation to the two compact realizations. It intertwines the
ordinary actions by right translation. For the origin, write the evaluation
point as the twisted right translate of $j_P(1)$ by $y$. The outer action
then uses $j_Q(1)$ as its Levi argument. `Stages.inner` applies the given
scalar relation and the inner action at $1$, contributing $c$ and the inner
root at $1$. The outer root at $j_Q(1)$ times this root equals the direct
root at $1$. The ambient character at $y$ is common to both sides, and the
direct phase at the identity is one. This leaves precisely the scalar and
phase in the displayed trace identity. `Stages.trace` concludes by invariance
of the twisted distribution under representation equivalence and linearity
in the origin operator.
