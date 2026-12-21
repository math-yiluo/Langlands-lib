# Reduced strata of constant cameral defect

`Langlands.Ngo.Hitchin.cameralDeltaLoci` proves
[`CameralDeltaLociStatement`](CameralDeltaLoci.md). This is Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §§5.6.1–2 and 5.6.5–6, printed
pp. 100–101 (`ngo-2010-fundamental-lemma-published`), for `cameralDelta` of the split
cameral family. The order of \(W\) is invertible in the ground field, and \(D\) acts freely
on the geometric points of the splitting cover \(P\). The order of \(D\) may be divisible by
the characteristic. The proof has three steps: constancy on strata, specialization, and the
reduced subschemes.

The final theorem applies `cameralDeltaLoci_of_specialization` to
`Langlands.AlgebraicGeometry.fibrewiseDefectSpecialization`, the proof of
`FibrewiseDefectSpecializationStatement`. The rest of the argument is in
`cameralDeltaLoci_of_specialization`, which takes that statement as a hypothesis.

## Constancy on strata along any map

`cameralDelta_free_strata` is the argument of `deltaConstantOnStrataFreeDeck` (module
`Langlands.Ngo.Hitchin.DeltaFreeDeckProof`) with an arbitrary map \(r:B\to U\) to the regular
base in place of `forgetToRegular`. `splitCameralFamily_geometry` gives two cases.

- The splitting scheme is empty. Then the split cameral family is empty, and
  `fibrewiseNormalizationDefect_of_isEmpty` gives the value \(0\) at every geometric point.
- Otherwise every base change of the split family is a reduced curve family. Every cameral
  normalization also gives an equivariant normalization of the split family.

In the second case `Langlands.Ngo.defect_on_strata_free` applies, with the stabilizer
hypothesis supplied by `splitCameralFamilyAction_stabilizer`. It gives two results. The
geometric defect is invariant under extension of algebraically closed fields. For a universal
cameral normalization over \(p:N\to U\) and any map \(r:B\to U\), the value
\(\delta(r(b))\) is constant on each stratum of every radicial stratification of
\(N\times_U B\to B\).

## Specialization

The split cameral cover over the curve family of \(U\) is a generically étale curve cover.
To see this, apply `cameralCover_isGenericallyEtaleCurveCover` with
`genericallyRegular_regularParameter`, and then `IsGenericallyEtaleCurveCover.of_finite_etale`
along the finite étale surjection `splitCameralFst`. The surjectivity of \(P\) over the curve
enters here. The base \(U\) is Noetherian because it is an open subscheme of a scheme of
finite type over a field. The action `splitCameralAction` of \(W\rtimes D\) gives
`splitCameralFamilyAction` after composing with the map to \(U\). So `cameralDelta` is the
defect \(\Delta\) of `FibrewiseDefectSpecializationStatement` for this cover.

Take a map \(r:B\to U\), a universal normalization \(p:N\to U\), and a radicial
stratification \(S\) of \(N\times_U B\to B\). Choose the constant value \(d(i)\) of
\(\delta\circ r\) on each stratum \(i\). For a geometric point \(v\) of \(B\),
`deltaAtPoint_closedPoint` and extension invariance identify \(d\) at the label of \(v\)
with \(\Delta(v\circ r)\). The second part of the specialization statement, applied to the
frontier stratification `S.strata` and \(d\), shows that \(d\) is antitone. It also shows
that every set \(\{b : m\le\delta(r(b))\}\) is closed. This proves the last assertion of the
statement for every \(r\).

## Closed upper sets and finite range on the base

`cameralNormalizationRepresentability` supplies a universal normalization \(p:N\to U\).
This map is locally of finite type and quasi-compact, and it is bijective on geometric points.
The projection \(N\times_U U\to U\) along the identity equals the composite of the
isomorphism `pullback.fst` with \(p\). So it has the same three properties, and
`radicialStratification` gives a radicial stratification \(S\) of it. Applying the previous
step to the identity of \(U\) and to \(S\), we obtain the following.

- Every set \(\{u : m\le\delta(u)\}\) is closed in \(U\).
- \(\delta = d\circ\) `S.strata.label` for some \(d\) on the finite index type, so
  \(\delta\) has finite range.

For any \(r:B\to U\) the range of \(\delta\circ r\) lies in the range of \(\delta\). Its upper
sets are preimages of closed sets under the continuous map \(r\).

No stratification of \(B\) is used for these two facts. The universal space and its
stratification exist over \(U\) itself.

## The reduced level loci

`hasDeltaLoci_of_isClosed` shows that a function \(\delta\) on a scheme \(B\) with finite
range and closed upper sets satisfies `HasDeltaLoci`. Fix \(m\). Then
\(\{\delta = m\} = \{m\le\delta\}\cap\{m+1\le\delta\}^c\), which is locally closed.

- \(Z\) is the closed subscheme of the vanishing ideal of the closed set
  \(\{m\le\delta\}\), with inclusion \(i\). It is reduced by
  `isReduced_vanishingIdeal_subscheme`. Its image is \(\{m\le\delta\}\) by
  `range_subschemeι_vanishingIdeal`.
- \(V\) is the preimage under \(i\) of the open complement of \(\{m+1\le\delta\}\). The image
  of \(V\) in \(B\) is \(\{m\le\delta\}\cap\{m+1\le\delta\}^c=\{\delta=m\}\).

Let \(g:T\to B\) be a quasi-compact morphism from a reduced scheme. Suppose \(\delta\circ g\)
is constant with value \(m\). Then `exists_lift_vanishingIdeal` lifts \(g\) to \(Z\). The lift
lands in \(V\), so `IsOpenImmersion.lift` factors it through \(V\). The factorization is
unique because the composite of the open immersion of \(V\) and the closed immersion \(i\)
is a monomorphism. Conversely, a factorization through \(V\) puts every \(g(t)\) in the image
of \(V\), where \(\delta\) has the value \(m\).

The conclusion `HasDeltaLoci B (fun b => δ (r b))` follows by applying this lemma to
\(\delta\circ r\).
