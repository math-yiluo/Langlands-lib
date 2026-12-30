# From regular vanishing to one compact correction on the group

`twistedCompactDefect` proves
[TwistedCompactDefectStatement](TwistedCompactDefect.md). The argument
uses two compact sets in different spaces. The first bounds the labels
of common regular points where a compact term can be nonzero. The second
is the closed support of a test on the Levi and applies to geometric
distributions, including those at singular points.

## A common bound on regular labels

For an ambient class $f$, `ordinary_bound` inserts the identified
`Geometry.raw` integrals into the ordinary recursion.
[`twistedReduction`](TwistedReductionProof.md) gives a compact set of
Levi representatives for the top class `S.top f`. Its image under the
continuous Levi parameter is compact. By conjugation invariance a point
with label outside that image misses the saturation, so its ordinary
compact term vanishes.

For a fixed Levi datum $i$, `ambient_bound` applies
[`twistedProjected`](TwistedProjectedProof.md) to the transfer of $f$
at each ambient parameter $j$. Let $K_i$ be the image of the finite
union of these compact sets under the target label for $i$. For
$y\notin K_i$, invariance makes the fibre over $y$ disjoint from every
one of the saturations. On a stable geometric input carried over $y$,
the linear extensions used in the individual sum agree with the original
rows. Each summand therefore vanishes, regardless of its coefficient.

`transfer_bound` obtains the compatible labels and cutoffs from
[`twistedParameters`](TwistedParametersProof.md). For the normalized
evaluation $\delta_p$ of a common regular point,
[`twistedLift`](TwistedLiftProof.md) supplies a transfer presentation
over its singleton label. Outside $\bigcup_i K_i$, `S.computes` expresses
the endoscopic compact term as a sum of zero individual values. Taking
the union with the ordinary bound proves simultaneous vanishing for
all $f$, before any use of the induction or germ hypotheses.

## Lifting the correction and evaluating it

Write $\Delta=I^{\mathcal E}-I$ and
$\theta={}^c\theta-{}^c\theta^{\mathcal E}$, with the order of the two
theta maps given by [the link subtraction](WeightedDifference.md).
Substitution of the two zeros in [`twistedLinks`](TwistedLinksProof.md)
gives the required `Epsilon.Away` identity. With both local induction
hypotheses and the given expansions at `twistedDimension`,
[`twistedPatching`](TwistedPatchingProof.md) gives a linear compact
class correction $c$ on the admissible test subspace. Choose a linear
right inverse $s$ to the quotient map `M.tests.classOf` and set
$u=s\circ c$. Thus $[u(f)]=c(f)$ and

$$
 \epsilon(f)=\theta(f)+\operatorname{ofCompact}([u(f)]).
$$

For every geometric distribution $\delta$, patching gives finite
support of the height functionals and identifies their sum on
$\epsilon(f)$ with $\Delta(\delta,f)$.
[`twistedSupport`](TwistedSupportProof.md) identifies the geometric
space with the parameter-supported subspace over all labels.
[`Epsilon.evaluation`](EpsilonEvaluationProof.md) then identifies the
same sum on the compact inclusion with the original $\delta$. Hence

$$
 \Delta(\delta,f)=
 \left(\sum_a \delta\circ\operatorname{component}_a\right)(\theta(f))
 +\delta([u(f)]).
$$

Take $\Omega=\operatorname{tsupport}(u(f))$, compact by the
Schwartz–Bruhat property. If a set $O$ carrying $\delta$ misses the
saturation of $\Omega$, the identity conjugator shows that $O$ misses
$\Omega$ itself. The `onSet` clause of `Carried` annihilates $[u(f)]$.
This one $\Omega$ works for all the stated pairs $(\delta,O)$ and
requires no compactness of the inverse image of the regular label bound.
