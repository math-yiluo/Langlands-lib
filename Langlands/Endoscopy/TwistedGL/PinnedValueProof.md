# Pinned transport of normalized GL values

`Langlands.Endoscopy.TwistedGL.pinnedValue` proves `PinnedValueStatement`.
Write $\theta$ for the pinned twist `glTwist c n hc` of $\mathrm{GL}_n(F)$,
$r$ for the reversal of block indices, $B'$ for `B.reverse`,
$\theta(\sigma)=r\sigma r$ for `thetaWeyl σ` and $\theta(s)_i=-s_{r(i)}$ for
`thetaParameter s`. Write $J$ for `thetaTensor`, the reindexing of the
inducing tensor product by $r$.

The statement is the transport of normalized values in the left rectangle
of the proof of Theorem 3.4.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`), pp. 71–72. The
proof below follows the explanation in the Markdown of
`PinnedValueStatement`. It conjugates a whole normalized rational family
by the pinned pullbacks. It then checks the defining properties of the
conjugate on the convergence chamber, where the intertwining integral
defines the unnormalized operator.

The module imports `PinnedPullbackProof`, `PinnedMeasureProof` and
`PinnedFactorsProof`. They prove `PinnedPullbackStatement`,
`PinnedMeasureStatement` and `PinnedFactorsStatement`. The final step is

```lean
theorem pinnedValue : PinnedValueStatement.{u,v,z} :=
  pinnedValue_of pinnedFactors (integralTransport pinnedMeasure)
```

with explicit universe arguments in the Lean source.

## Reduction to two transport properties

`pinnedValue_of` derives the statement from `PinnedFactorsStatement` and
from the proposition `IntegralTransport` defined in this file.
`IntegralTransport` says the following. Let $M$ be given, for every section
and group element, by the intertwining integral for $\sigma$ at $\theta(s')$
(`IsIntertwiningIntegral`). Then its conjugate `conjNum … s' M` is given by
the intertwining integral for $\theta(\sigma)$ on the blocks
`thetaBlocks … π` at $s'$. Here `conjNum` is
`targetMap ∘ M ∘ sourceMap`. The map `sourceMap` is
$I(\theta\pi,s')\to I(\pi,\theta s')$, the inverse of a pinned pullback
after the identification $\theta\theta s'=s'$. The map `targetMap` is
$I(\sigma\pi,\sigma\theta s')\to I(\theta(\sigma)\theta\pi,\theta(\sigma)s')$,
a pinned pullback followed by the cast of the shape
`permutedShape_reverse_thetaWeyl`. The pullbacks come from `pinnedPullback`
(through `pinnedChoice`). `sourceMap_eval` and `targetMap_eval` give their
values: $(\mathrm{sourceMap}\,f')(g)=J^{-1}f'(\theta g)$, and
$(\mathrm{targetMap}\,y)(g)$ is the cast of $J\,y(\theta g)$.

Unpacking `IsNormalizedTo`, the hypothesis provides a normalized rational
family $\mathcal P$ (`IsNormalizedPresentation`) that is regular at $s$,
with $A$ the cast of the value of $\mathcal P$ at $s$. The operator
$A_\theta$ is the cast of the value of `conjFamily … P` at $\theta(s)$,
where `P` is the Lean name of $\mathcal P$.

* **The conjugated family.** `conjFamily P` is a `RationalFamily` for
  $(B',\theta(\sigma),\theta\pi)$. Its denominator is the denominator of
  $\mathcal P$
  composed with $\theta$ on parameters (`regularFunctionThetaPullback`,
  built from `revInvCoordinates`, the map
  $x\mapsto (x_{r(i)}^{-1})_i$ on $(F^\times)^m$). Its numerator at $s'$ is
  `conjNum` of the numerator of $\mathcal P$ at $\theta(s')$. Its chart
  numerators conjugate those of $\mathcal P$ by the twisted compact pictures `sourceChart` and
  `targetChart`, evaluated at the pulled back unramified character
  `thetaParameterPoint`. `isPolynomialOperatorOn_thetaPullback` keeps
  them polynomial. `conjFamily_denAt` and `conjFamily_value` identify the
  denominator and the value at $s'$ with those of $\mathcal P$ at
  $\theta(s')$.
* **Regularity.** Since $\theta\theta s=s$, the denominator of the conjugate
  at $\theta(s)$ is the denominator of $\mathcal P$ at $s$, which is
  nonzero.
* **Normalized presentation.** `conjFamily_isNormalizedPresentation`
  transports the presentation $\mathcal P=(N/D)\,\mathcal P_0$ of
  $\mathcal P$ by an unnormalized family $\mathcal P_0$ (`P₀`). `PinnedFactorsStatement` gives the reversed pair data
  `thetaPairs L`, `thetaPairs e`. Their normalizing numerator and
  denominator at $s'$ equal those of $L,e$ at $\theta(s')$. The relation
  between the numerators of $\mathcal P$ and $\mathcal P_0$ with cleared
  denominators then
  transports through the linear map `conjNum` (`conjNum_smul`).
  `conjFamily_isSelfDualUnnormalized` shows that `conjFamily P₀` is again
  self-dual unnormalized, with the same chamber constant. By
  `mem_permutationInversions_theta`, an inversion $(i,j)$ of $\sigma$ gives
  the inversion $(r(j),r(i))$ of $\theta(\sigma)$. Moreover
  $\theta(s')_i-\theta(s')_j=s'_{r(j)}-s'_{r(i)}$, so the chamber for
  $\theta(\sigma)$ at $s'$ gives the chamber for $\sigma$ at $\theta(s')$.
  There `IntegralTransport` turns the integral formula for
  $\mathcal P_0$ into the one for its conjugate.
* **Section formula.** `conjValue_section` evaluates both sides with
  `sourceMap_equiv_eval` and `targetMap_eval`. It gives
  $A_\theta(Pf)=Q(Af)$ for all pinned pullbacks $P,Q$, which are unique by
  `pinnedPullback_eq`.

## The transport of the intertwining integrals

`integralTransport` proves `IntegralTransport` from
`PinnedMeasureStatement`. That statement gives
$\theta(N'_\sigma)=N'_{\theta(\sigma)}$ for the target radicals
`targetRadical`. It also gives a homeomorphism $e$ between the integration
quotients that sends the class of $x$ to the class of $\theta(x)$. For the
Borel structure on $F$ and every additive Haar measure $\mu$, $e$ carries
`inversionMeasure … B μ σ` to `inversionMeasure … B' μ θ(σ)`. The proof
uses it with $\mu$ the self-dual measure `ν.val.measure`.

Fix $f'\in I(\theta\pi,s')$ and $g'$. Apply the hypothesis to
`sourceMap f'` at $\theta(g')$.

1. `HasIntegral.map_of_comp` pushes the weak integral forward along
   `leviTwist`, the restriction of $\theta$ from the block diagonal
   subgroup of $B$ to that of $B'$. It also applies `leviTensorTwist`,
   which is $J$ as an intertwining map between the embedded inducing
   representations of $\pi[\theta(s')]$ and of $\theta\pi[s']$. The latter
   rests on `glTwist_leviEmbedding`: on block $i$ of $B'$, $\theta(x)$ is
   the twist $\theta$ of block $r(i)$ of $x$, since the two signs from the
   common block offset cancel (`twist_leviProjection`). It also uses
   $|\det\theta(a)|^{-t}=|\det a|^{t}$ (`twist_power`), which holds because
   $c$ preserves the normalized absolute value
   (`LocalField.residueNormalizedAbsoluteValue_map`).
2. `hasIntegral_of_measurePreserving` changes variables along the
   measurable equivalence underlying $e$.
3. The integrand at the class of $x\in N'_\sigma$ is the section evaluated
   at $xg$. Its image under $e$ is the class of $\theta(x)$, and
   `sourceMap_eval` with $\theta\theta=1$ (`glTwist_glTwist`) gives
   $J\bigl((\mathrm{sourceMap}\,f')(x\,\theta g')\bigr)=f'(\theta(x)\,g')$.
   This is the integrand for $\theta(\sigma)$.
4. For the value, `glTwist_weylRepresentative_reverse` gives
   $\theta(w_{B',\theta(\sigma)})=w_{B,\sigma}$. It follows from
   `glTwist_titsLift`: the pinned twist of the Tits lift of a coordinate
   permutation $w$ is the Tits lift of $\theta(w)$, as in AGIKMS,
   Lemma 3.2.1, p. 66. It also uses `thetaWeyl_blockPermutation`, by which
   conjugation by the longest element carries the block permutation of
   $\sigma^{-1}$ for $B$ to that of $\theta(\sigma)^{-1}$ for $B'$.
   `thetaTensor_reindex_symm` exchanges $J$ with the reorderings of the
   tensor factors by $\sigma$ and by $\theta(\sigma)$, up to the cast of
   the shape. With `conjNum_apply` and `targetMap_eval`, the value of the
   transported integral becomes the value required for
   `conjNum … s' M`.

The Lean proofs of the Tits-lift, Levi and tensor lemmas are in this file.
They do not use `TwistedWeylStatement` or `TwistedSubgroupsStatement`.
