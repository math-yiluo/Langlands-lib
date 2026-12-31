# The maximal unipotent coefficient and the individual integral

`unipotentComparisonLaws` proves `UnipotentComparisonLaws`. For a given
`UnipotentDevelopment`, write $\delta$ for the stable input and $\gamma$
for its transfer. The ordinary and endoscopic logarithmic tensors agree
in every lattice class, and the individual endoscopic integral at $\delta$
equals the ordinary integral at $\gamma$. The proof recovers both the
last tensor and the integral from a single comparison of scalar germs.

This is the positive relative rank argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.1.4(ii)–(iii),
printed pp. 318–320 (PDF pp. 345–347), especially (4) and the final
paragraph on p. 320. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
The theorem assumes regular comparison, equisingular expansions and the
local induction hypotheses. The development supplies the two unipotent
expansions, the translation law and the data for the coefficient formula.

## Reduction to the greatest lattice

Let $S$ be the root numerators in the chart, $N>0$ their common
denominator, $n>0$ the relative rank and $J_*$ the given class containing
all of $S$. Each class $J$ is generated over $\mathbb Z$ by an independent
$n$-tuple from $S$, hence $J\subseteq J_*$. If $J$ contained every root,
the same argument would give $J_*\subseteq J$. Thus for $J\ne J_*$ the
set `rootsIn S J` is a proper subset of $S$.

In `lower`, this strict inclusion permits use of the subsystem data in
the sum case of `UnipotentFormula`. Applying `endoscopicRestrictionLaws`
with the primed stable comparison, the matching basis weights and the
subsystem identity gives equality of the two tensors at $J$. In the
identity case `rhoIdentityJ_eq` cancels the stable correction in the
ordinary quotient, and the transfer identity identifies the input with
$\gamma$.

## Comparing the translates

`localCoefficient` identifies the stable fibre with the one over the
parameter of $1$ and the source fibre with `sourceOver M {1}`. This gives
the two support assertions for $\delta$ and $\gamma$. Write $I$ for the
ordinary row, $I^{\mathcal E}$ for the descended endoscopic row, $T_i$
for the individual transfer and $I_i$ for the individual endoscopic row.
Applying `endoscopicIntegral_transfer` to a family supported at $i$ and
using `weightedFamilySum_single` on both sides gives

$$
 I^{\mathcal E}(T_i\eta)=I_i(\eta)
$$

for each stable geometric input $\eta$ (`individual`). This uses the
kernel inclusion `C.descends`.

By `equisingularComparisonLaws` the rows agree on each equisingular
class. The kernel of $I^{\mathcal E}-I$ therefore contains their sum
`equisingularSupport L`. For generic $a$ near one, the chart puts the
translate $a\gamma$ in this sum, and `moves` identifies it with the
transfer of the primed input at $\xi(a)$. Applying `individual` to that
input proves the generic equality of the two functions being expanded.
For each intermediate term the development uses a common geometric
coefficient. The induction hypothesis on the selected row of the larger
Levi identifies the two evaluations at that coefficient. In both steps
`sourceStabilityLaws` converts measured agreement into equality of rows
on the specified distributions.

## Separating the last tensor from the constant

Fix a test $f$. Let $u,v$ denote the ordinary and individual endoscopic
functions on translates evaluated at $f$, and let $g,h$ be their respective
approximations. Set $x=I(\gamma)(f)$ and $y=I_i(\delta)(f)$. Write
$[\cdot]$ for the germ at one allowing Haar-null exceptions. With $b$ the
common intermediate contribution and $p_J,q_J$ the ordinary and endoscopic
tensors tested at $f$, the expansions give

$$
 [g]=[x]+b+\sum_J p_J,\qquad [h]=[y]+b+\sum_J q_J.
$$

By the nonmaximal comparison the function $k=g-h+y-x$ satisfies
$[k]=p_{J_*}-q_{J_*}\in\texttt{rationalU}(F,N,S,n,J_*)$. On each
admissible domain the inequality
$|\alpha(a)-1|_F>c\,d(a)\ge 0$ for every $\alpha\in S$ excludes the
root walls. Hence near one on that domain $u=v$, so

$$
 k-(y-x)=(g+v)-(u+h).
$$

The estimates $g\sim u$ and $v\sim h$ give $k\sim y-x$ with a positive
power saving. Since $n>0$, $0\notin S$ and the radius has the chart's
coordinate bound, `rationalSpaceLaws` gives both $[k]=0$ and $y-x=0$.
This is the step `separate` in Lean.

Thus the two tested maximal coefficients agree for every $f$. The
logarithmic space is finite dimensional by `rationalSpaceLaws`, so
`testInjection` gives equality of the tensors modulo the ordinary
induction annihilator. Equality of the constants for every $f$ gives
equality of the individual and ordinary integrals as distributions.

## Passing to the source over the identity

For the final implication, suppose the individual transfer images of
the stable fibres over the identity span the source there and every
stable input there with nonzero transfer admits a development. Each such
transfer belongs to $\ker(I^{\mathcal E}-I)$ by `individual` and the
comparison of constants. A zero transfer already belongs to this kernel
by linearity. The kernel therefore contains `unipotentSpan` and hence
`sourceOver M {1}`. Applying `sourceStabilityLaws` in the reverse
direction gives `MeasuredAgreement` with the measure factors restored.
