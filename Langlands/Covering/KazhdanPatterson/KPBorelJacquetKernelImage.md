# Images as intersections of kernels and kernels as sums of images

Write `V(R)` for the genuine normalized principal series
`(R.principalSeries hn).obj` of a Kazhdan–Patterson cover of `GL_r`. An
intertwiner `V(R) → V(R')` is a `KPPrincipalSeriesIntertwiner hn R R'`. The
central character of `R` is `ω`. For a lift `g` of a Weyl element `w`, its
twist is `kpWeylTwist σ hg ω`.

Both theorems take two results of Kazhdan–Patterson as hypotheses:
Proposition I.2.1 (`KPPrincipalBorelJacquetStatement`) and Lemma I.2.7
(`KPPrincipalBorelAdjunctionStatement`). Both also assume that `ω` is regular
(`IsKPRegular`).

## Contents

- `range_eq_iInf_ker_of_kpBorelJacquet`. Let `I : V(R₀) → V(R)` be nonzero,
  and let `J i : V(R) → V(R_i)` be a family with `J i ∘ I = 0` for every `i`.
  Suppose that for every Weyl element `w ≠ 1` there are:
  - a lift `g` of `w`;
  - an index `i`;
  - an intertwiner `T : V(R_i) → V(R')` with `T ∘ J i ≠ 0`, where the central
    character of `R'` is the `w`-twist of `ω`.

  Then `range I = ⨅ i, ker (J i)`.
- `ker_eq_iSup_range_of_kpBorelJacquet`. Let `I : V(R) → V(R₀)` be nonzero,
  where the central character of `R₀` is the `w₀`-twist of `ω` for a lift
  `g₀` of `w₀`. Let `J i : V(R_i) → V(R)` be a family with `I ∘ J i = 0` for
  every `i`. Suppose that for every Weyl element `w ≠ w₀` there are:
  - a lift `g` of `w`;
  - an index `i`;
  - an intertwiner `T : V(R) → V(R')` with `T ∘ J i ≠ 0`, where the central
    character of `R'` is the `w`-twist of `ω`.

  Then `ker I = ⨆ i, range (J i)`.

These are the shapes of Kazhdan–Patterson, Theorem I.2.9(c) and (d). In (c),
`I` is the longest-element operator into the reflected exceptional datum and
the `J i` are the outgoing simple-reflection operators. In (d), `I` is the
same operator and the `J i` are the incoming simple-reflection operators.

## Proofs

In both theorems the inclusion `range I ≤ ⨅ i, ker (J i)`, or
`⨆ i, range (J i) ≤ ker I`, is the vanishing of the composites. The reverse
inclusion is `le_of_kpBorelJacquetCriterion` (the module
`Langlands.Covering.KazhdanPatterson.KPBorelJacquetCriterion`), with the
following intertwiner for each Weyl element.

For the image, take `A = range I` and `B = ⨅ i, ker (J i)`.
- At `w = 1`: the identity of `V(R)`, with the lift `1`
  (`kpWeylTwist_one`). It is nonzero on `A` because `I ≠ 0`.
- At `w ≠ 1`: the composite `T ∘ J i`. It is nonzero and vanishes on `B`.

For the kernel, take `A = ⨆ i, range (J i)` and `B = ker I`.
- At `w₀`: `I` itself. It is nonzero and vanishes on `B`.
- At `w ≠ w₀`: `T`. It is nonzero on `range (J i) ≤ A`.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See Theorem I.2.9(c), (d) and its proof, pp. 72–73 (PDF pp. 39–40).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
