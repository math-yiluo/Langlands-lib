# Rational normalizers and the matching rows of a Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.2–4 pp. 59–63 and I.4.11 pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
compare the choices of identification of a relevant Levi by automorphisms
of the pair. This module derives the geometric part of the comparison
in [PairAction](PairAction.md) from a rational normalizer element and
alignment of the two Levi norm charts.

## The action on the source

Fix a source Levi with translated embedding $j$, and let $g$ be in its
rational normalizer. `SourceLevi.normalizerIso` is an algebraic
isomorphism of twisted charts. Its linear part comes from the restriction of
$\operatorname{Int}(g)$ proved in [NormalizerRegular](NormalizerRegular.md).
Its offset is the Levi coordinate of $g j(1)g^{-1}$. The relation between
the two adjoint actions at the origins follows by composing with the
monomorphism of the underlying Levi and using covariance of the twisted
adjoint action. For the affine map $k$ this gives

$$
 j(k(y)) = g j(y) g^{-1}.
$$

The formula follows by multiplying the linear and origin identities.
Base change preserves both identities, so `normalizerIso_geometric`
proves the formula on all geometric points. On rational points the map
agrees with `twistedMap` at $g^{-1}$, since `TwistedSpace.conj` uses
the inverse on the left.

## Equality of the ambient matching fibers

Assume `LeviMatching.Forward` for the two specified Levi embeddings,
and assume `ChartIso.Aligns` for this source action and a target Levi
chart isomorphism $I$. For each semisimple target Levi point $\delta$
over the local field, `Forward.normalizer_related` identifies the
entire **geometric** source fibers of the ambient images of $\delta$
and $I(\delta)$. No regularity or existence of a rational match is
needed for this assertion.

Indeed `NormData.target_parameter` produces a geometric matching point
$y$ in the Levi. Alignment transports the match to $k(y)$.
Forward matching puts these two matching pairs in the ambient charts.
By the conjugation formula, the second source point also matches the
first target. Now `NormChart.sameFiber` applies uniqueness of the source
geometric class over either target and stability under geometric
conjugation. Quantifying over the same regular ambient source witnesses
proves `Forward.normalizer_strong`.

## Paired lifts and factors

`LeviMatching.pairAction_of_normalizer` assumes that for paired lifts
$p,q$ with $q$ a common row, the auxiliary Levi point $p$ is regular
after embedding upstairs. This is a condition on the auxiliary target.
Projecting the lifts gives semisimple points related by $I$. The preceding
strong-locus result supplies the ambient row condition on $p$, and
[ChartNorm](ChartNorm.md) transports Levi rows and rational matching loci.
These facts give the three geometric fields of `PairAction` with the
specified $g$ and $k$.

The ratio of the moved bifactors and one absolute normalization whenever
moves exist remain hypotheses, with the multiplier $w(p,q)\omega(g)^{-1}$
for the absolute factor as in [PairAction](PairAction.md). The result
does not construct a normalizer representative for a given target
symmetry or assert the alignment or those factor comparisons.
