# Rational motion from partner moves

Module `Langlands.Endoscopy.Weighted.FacetMotionPaired`.

`facetMotion_of_pairedMoveAll` proves
`FacetPairedMoveAllStatement → FacetMotionStatement` in the universes
`i x y r u u'` (see [FacetPairedMoveAll](FacetPairedMoveAll.md) and
[FacetMotion](FacetMotion.md)). Rational motion with common grade isomorphisms is
the case of partner moves where the conjugate charts are the charts themselves.

## The instance

Given the data of `FacetMotionStatement`, apply the statement with the restricted
charts `M := C`, `M' := E`, the root subsystem `R` itself, the identity morphisms
`𝟙 C.G` and `𝟙 E.G`, the unit transporters `g = g' = 1` and the transport `s := t`.
The hypotheses are supplied by [FacetMotionBridge](FacetMotionBridge.md):

* `Chart.restricts_refl` gives `C.Restricts C` along the identity, and likewise
  for `E`;
* `Chart.pairedTransporters_one` gives `C.PairedTransporters E 1 1`;
* the composite `1 ≫ (𝟙 C.G).hom.hom` equals `1` (`Category.comp_id`), so
  `Chart.Realizes.rechart_of_eq_one` gives that the conjugate charts realize $t$,
  `Chart.Coordinates.rechartOfEq` turns `f` and `b` into coordinates of the
  conjugate charts with the same coordinate map, hence the same lattices and
  leading maps, and `Chart.carriesTo_of_eq_one` identifies `CarriesTo` for the
  conjugate chart with `Carries`.

The given element carrying $v$ to $w$ supplies the existence hypothesis. The
statement returns $n$ in `C.G` and $n'$ in `E.G` that carry $v$ to $w$, together
with the implication on leading terms at every depth.

## The grade isomorphisms

`Chart.Coordinates.exists_gradeEquiv_of_lattice_iff`
([FacetGradeEquiv](FacetGradeEquiv.md)) applied to the adjoint action of $n$
(`Chart.rationalAdjointEquiv C n`), whose lattice condition is
`Chart.Carries.smul_mem_lattice_iff`, gives additive isomorphisms
$\tau_d:\texttt{t.grade v d}\simeq\texttt{t.grade w d}$ with
$\operatorname{lead}_{f,w,d}(nX)=\tau_d(a)$ whenever
$\operatorname{lead}_{f,v,d}(X)=a$. This is `Chart.GradedMotion f v w n τ`.

## The second field

For $n'$ the lattice condition is again `Chart.Carries.smul_mem_lattice_iff`. For
the leading condition let $Y$ lie in the lattice of `b` at $(v,d)$ with leading
term $a\in\texttt{t.grade v d}$.

1. The leading maps of `f` and `b` at $(v,d)$ and at $(w,d)$ have ranges
   `t.grade v d` and `t.grade w d` (`descent`). Choose $X$ in the lattice of `f`
   at $(v,d)$ with leading term $a$, so that
   $\operatorname{lead}_{f,w,d}(nX)=\tau_d(a)$, and $Z$ in the lattice of `b` at
   $(w,d)$ with $\operatorname{lead}_{b,w,d}(Z)=\operatorname{lead}_{f,w,d}(nX)$.
2. The statement applied to $nX$ and $Z$ gives
   $\operatorname{lead}_{f,v,d}(X)=\operatorname{lead}_{b,v,d}(n'^{-1}Z)$. Hence
   $\operatorname{lead}_{b,v,d}(Y-n'^{-1}Z)=0$, and $Y-n'^{-1}Z$ lies in the strict
   lattice of `b` at $(v,d)$ (`Chart.Coordinates.leading_zero_iff`).
3. By `Chart.Carries.smul_mem_strict_iff`, $n'Y-Z$ lies in the strict lattice of
   `b` at $(w,d)$. So
   $\operatorname{lead}_{b,w,d}(n'Y)=\operatorname{lead}_{b,w,d}(Z)=\tau_d(a)$.

This is `Chart.GradedMotion b v w n' τ`, with the same $\tau$.
