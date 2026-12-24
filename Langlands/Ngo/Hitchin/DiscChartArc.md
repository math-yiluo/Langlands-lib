# The invariant arc of the disc chart

Module `Langlands.Ngo.Hitchin.DiscChartArc`.

Let `a` be a parameter of the twisted Chevalley bundle `E.twistedBase D` over a
geometric point `t : Spec K → Spec k`, let `d` be a formal disc of the curve over
`t`, and let `r` be a line frame and `s` a torsor frame over the disc. The module
`Langlands.Ngo.Hitchin.CameralDiscChart` defines the disc point `DiscChart.base`
of the parameter and its coordinates `DiscChart.chart E D a d r` in the line frame.
Reading these coordinates also in the torsor frame gives the split quotient
coordinate `Cameral.FixedChart.param s (chart E D a d r)`, a morphism from
`Spec K⟦X⟧` to the invariant quotient `Spec (toralInvariants k R)`; it is the
spectrum of a `k`-algebra homomorphism `a₀`, the invariant arc of the parameter at
the disc (the local datum at a point of the curve used in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §4.8, to compare the global constructions with the
local ones on the completed disc). This module shows that the extension
`Local.extendArc a₀` of `a₀` to the field `K` satisfies the frame condition that
`Hitchin.CameralPicardDiscs` and `Hitchin.IsSectionArc` ask of the arc `α` at the
disc, and records the existence of the arc and of the lift of a disc to the cover
representing the outer torsor.

## Contents

- `exists_coverLift_eq s₀ hR s`: if the cover `R` represents the torsor `ρ` through
  the section `s₀` (every `Z → R` is determined by the pullback of `s₀`, the
  bijectivity `hR` that `CameralPicardDefectStatement` assumes), every frame `s`
  over `Z` is the pullback of `s₀` along some `f₀ : Z → R`.
- `exists_coverLift s₀ hR g`: for `K` algebraically closed and any morphism
  `g : Spec K⟦X⟧ → Y`, there is a morphism `Over.mk g ⟶ R`. The frame over the disc
  comes from `DeltaCodimension.DiscCover.torsorFrame`.
- `spec_map_id`: the spectrum of `PowerSeries.map (RingHom.id K)` is the identity.
- `discPoint_id`: restricting the parameter along the extension of the disc by the
  identity of `K` (`DeltaCodimension.discPoint d (RingHom.id K) spec_id_comp a`) gives
  `DeltaCodimension.discMap d (RingHom.id K) ≫ DiscChart.base E D a d`.
- `baseCoords_comp`: the coordinates `E.baseCoords e u x` in a line frame and a torsor
  frame are natural in the test object: restricting both frames and the point along
  `g` gives `g ≫ E.baseCoords e u x`.
- `param_chart`: the split quotient coordinate of the disc chart is
  `(E.baseCoords r s (base E D a d)).left ≫ pullback.fst _ _` (definitional).
- `discMap_extendArc E D a d r s a₀ hp`: for any `k`-algebra structure on `K` and any
  `a₀ : toralInvariants k R →ₐ[k] K⟦X⟧` with
  `hp : param s (chart E D a d r) = Spec.map a₀`,
  `DiscCover.discMap (Local.extendArc a₀) ≫ Spec.map (invariantScalarMap k K R)`
  equals the invariant coordinate of the parameter on the disc extended by the
  identity of `K`, read in the restricted frames:
  `(E.baseCoords (r.restrict (discMap d id)) (ρ.F.map (discMap d id).op s)
  (discPoint d id spec_id_comp a)).left ≫ pullback.fst _ _`. With the algebra
  structure `(Spec.preimage t).hom.toAlgebra` this is literally the last condition of
  `CameralPicardDiscs` and of `IsSectionArc` for `α := Local.extendArc a₀`.
- `param_chart_structure ht`: for a `k`-algebra structure on `K` with
  `ht : Spec.map (algebraMap k K) = t`, the split quotient coordinate lies over the
  structure morphism `Spec K⟦X⟧ → Spec k` of constant power series.
- `arc E D a d r s ht` (definition): the `k`-algebra homomorphism
  `toralInvariants k R →ₐ[k] K⟦X⟧` whose underlying ring homomorphism is
  `Spec.preimage` of the split quotient coordinate; it is `k`-linear by
  `param_chart_structure`.
- `param_arc`: `param s (chart E D a d r) = Spec.map (arc E D a d r s ht)`.
- `discMap_extendArc_arc`: `discMap_extendArc` for `a₀ := arc E D a d r s ht`, with no
  further hypothesis.
- `spec_preimage_algebra`: the algebra structure `(Spec.preimage t).hom.toAlgebra`
  satisfies `ht`.

## Proof

`discMap_extendArc` rewrites the disc point by `discPoint_id` (which uses
`FormalDisc.extend_id` of `Langlands.Ngo.Hitchin.DiscLaurent` and `spec_map_id`), moves
the restriction out of the coordinates by `baseCoords_comp` (naturality of the line
chart, `LineTwist.chart_natural`, and of the torsor chart), identifies the remaining
coordinate with the split quotient coordinate by `param_chart` and replaces it by
`Spec.map a₀` using `hp`. On the left, `Spec.map` turns the composite into the
spectrum of `extendArc a₀ ∘ invariantScalarMap k K R`, which is `a₀` by
`Local.extendArc_apply`.

`param_chart_structure` is the `Over` condition of the adjoint morphism defining
`param` (its target is the invariant quotient over `Spec k`), followed by the
pullback square of the curve family and `FormalDisc.over`. The `k`-linearity of `arc`
follows by injectivity of `Spec.map`, as in `Local.discCoordinates`.
