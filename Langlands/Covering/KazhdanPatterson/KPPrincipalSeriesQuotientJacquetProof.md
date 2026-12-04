# Borel Jacquet modules detect nonzero quotients of genuine principal series

`Langlands.KazhdanPatterson.kpPrincipalSeriesQuotientJacquet` proves
`Langlands.KazhdanPatterson.KPPrincipalSeriesQuotientJacquetStatement` at
universe `u`. For a cover of \(\mathrm{GL}_r(F)\) by the \(n\)-th roots of
unity given by any central cocycle \(\sigma\), with the topology of an open
local splitting, \((n:F)\neq 0\) and a faithful coefficient character: if a
genuine smooth representation \(Y\) is the image of a surjective morphism from
the genuine principal series of a continuous genuine character \(\omega'\) of a
maximal abelian subgroup of the covered torus, and the normalized Jacquet
module of \(Y\) for the covered Borel subgroup
(`kpNormalizedJacquet … (BlockShape.singletons r)`) is zero, then \(Y\) is
zero. No positivity of \(r\) is assumed.

This is the step of the proof of Kazhdan–Patterson, Corollary I.2.8, that
they justify by Bernstein–Zelevinsky 2.4. The Lean proof applies the Jacquet
detection theorem `kpUniformJacquet_detects_nontrivial` (module
`KPUniformJacquetDetection`) to induction from the covered torus, which is the
uniform covered Levi whose blocks all have size one.

## Declarations

- `kpRootShape_empty r : kpRootShape r ∅ = BlockShape.singletons r`. The
  standard block shape whose Levi has no simple roots is the shape of \(r\)
  blocks of size one.
- `subsingleton_of_torusInduction_quotient`: let \(B\) be a block shape equal
  to `kpRootShape r ∅`, \(\tau\) a genuine smooth representation of the
  preimage of the \(B\)-Levi, and \(f\) a morphism from the genuine normalized
  induction of \(\tau\) along \(B\) onto a genuine \(Y\), surjective on the
  underlying spaces. If the genuine normalized Jacquet module of \(Y\) along
  \(B\) is zero, then \(Y\) is zero.
- `kpPrincipalSeriesQuotientJacquet`: the proposition.

## Proof

1. `kpRootShape_empty`. The root subset of a shape is the complement of its
   set of cuts (`BlockShape.leviRootSubsetEquiv`). The singleton shape has
   \(r-1\) cuts by `BlockShape.cuts_card`, so its cut set is all of
   \(\{0,\dots,r-2\}\) and its root subset is empty. Then
   `kpRootShape_leviRootSubsetEquiv` gives the equality.
2. `subsingleton_of_torusInduction_quotient`. Substitute
   \(B=\) `kpRootShape r ∅` and suppose \(Y\neq0\). Let \(X\) be the pullback
   of \(Y\) to the covered standard Levi with all simple roots along
   `kpStandardLeviUnivEquiv`, the inclusion of that Levi, which is the whole
   cover. The inducing representation \(A=\tau\) lives on the covered
   standard Levi for the empty root set. It is cuspidal in the sense of
   `IsKPStandardCuspidal`, since the empty set has no proper subset.
   - Pulling back \(f\) shows that \(X\) is a quotient, hence a subquotient
     (`SmoothRep.IsQuotient.isSubquotient`), of the pullback of the induced
     representation. `kpAmbientInductionIso` identifies that pullback with
     `kpLeviInduction` of \(A\) from the empty root set to all roots.
     `kpLeviJacquet_identityIso` identifies the latter with its own Jacquet
     module along all roots.
   - Every block of `kpRootShape r ∅` has size one, by step 1. So
     `kpUniformJacquet_detects_nontrivial` applies with \(d=1\), the empty
     inducing root set, and both other root sets equal to all roots. It uses
     the cuspidal geometric lemma `kpLeviCuspidalGeometricLemma` and the
     transitivity of normalized Jacquet restriction from
     `kpLeviParabolicStages` (Jacquet restriction along a chain of standard
     Levis agrees with direct restriction). It gives that the Jacquet module
     of \(X\) along the empty root set is nonzero.
   - `kpAmbientJacquetIso` identifies that Jacquet module, as a vector
     space, with the underlying space of the genuine normalized Jacquet
     module of \(Y\) along `kpRootShape r ∅`. That space is zero by
     hypothesis, a contradiction.
3. `kpPrincipalSeriesQuotientJacquet`. The genuine principal series
   `kpGenuinePrincipalSeries` is by definition the genuine normalized
   induction along `BlockShape.singletons r` of `genuineTorusInduction`.
   Step 2 applies with \(B=\) `BlockShape.singletons r` by step 1.

The detection theorem follows the support argument of Bernstein–Zelevinsky
2.14(1). It takes a root subset \(L\) of least cardinality at which the
Jacquet module of \(X\) is nonzero. By transitivity that module is cuspidal,
and so is an irreducible subquotient \(Z\) of it. By exactness and
transitivity \(Z\) is a subquotient of the Jacquet module at \(L\) of the
induced representation, and the cuspidal geometric lemma places it in one
graded piece. Zero pieces are impossible, and pieces induced from proper
Levi subgroups are excluded by `kpLeviCuspidalSplitting`. A remaining piece
makes the covered Levi for \(L\) conjugate to the inducing uniform Levi, so
the two root subsets coincide; here both are empty.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
  IHÉS 59 (1984), 35–142 (literature id
  `kazhdan-patterson-1984-metaplectic-forms`): proof of Corollary I.2.8,
  printed p. 71 (PDF p. 38), which deduces this vanishing from
  Bernstein–Zelevinsky 2.4.
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ÉNS (4) 10 (1977), 441–472
  (literature id `bernstein-zelevinsky-1977-induced-i`): 2.3 and Theorem
  2.4(a), (d), printed pp. 446–447 (PDF pp. 7–8); Lemma 2.12, Corollary 2.13
  and 2.14(1), printed pp. 448–449 (PDF pp. 9–10).
- E. Kaplan and D. Szpruch, *A note on the representation theory of central
  extensions of reductive p-adic groups*, Comm. Algebra 51 (2023), 4363–4371
  (literature id `kaplan-szpruch-2023-central-extensions`), §3, printed
  pp. 4366–4369 (PDF pp. 5–8): these results of Bernstein and Zelevinsky
  hold for finite central extensions.
