import Langlands.Endoscopy.GeometricTransfer.GeometricNormSupport
import Langlands.Endoscopy.SimultaneousTransfer.LeviStrong

/-! # The norm relation in twisted trace coordinates -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.GeometricNorm
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
local notation "K" => AlgebraicClosure F
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

theorem closed_torus {L : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom L.X.hom]
    {β : L ≅ L} (C : NormChart (geometricTwist α) β) (ha : FiniteGeometricOuterOrder α)
    (t : rationalPoints C.P.torus.toGrp) :
    TwistedTrace.ClosedOrbit (geometricTwist α) (C.sourceT t * C.e) := by
  have hG := C.P.isConnectedReductive
  have := hG.smooth
  have : IsAffine (geometricGroup G).X.left := isAffine_of_isAffineHom (geometricGroup G).X.hom
  apply twistedClassZariskiClosed K _ hG _ ha
  have h := C.P.isBorelPair_negativeBorelHom
  obtain ⟨f, hf⟩ := h.2.2
  have he : (adjointAt (geometricTwist α) (C.sourceT t * C.e)).hom =
      C.a.groupIso.hom ≫ ((geometricGroup G).innerIso (C.sourceT t)).hom := by
    rw [C.pinned, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc,
      ← innerIso_mul_hom]
  refine ⟨_, _, _, _, h, C.a.negativeBorelIso ≪≫ GroupScheme.innerIso _ (rationalPoints.map f t),
    CartanConjugacyDensity.groupIso C.a.torusIso ≪≫ GroupScheme.innerIso C.P.torus.toGrp t, ?_, ?_⟩
  · have ht : C.sourceT t = rationalPoints.map C.P.negativeBorelHom (rationalPoints.map f t) := by
      rw [NormChart.sourceT, ← hf]
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [he, ← Category.assoc, ← C.a.negativeBorelIso_hom_comp, Iso.trans_hom,
      Category.assoc, Category.assoc, ht, rationalPoints.map_apply, innerIso_hom_comp]
  · rw [he, ← Category.assoc, C.a.square, Iso.trans_hom, Category.assoc, Category.assoc,
      innerIso_hom_comp]
    rfl

variable (N : NormData α θ) (D : TwistedTrace.Coordinates α) (A : TwistedTrace.Coordinates θ)
  (ha : FiniteGeometricOuterOrder α) (hθ : FiniteGeometricOuterOrder θ)

/-- Graph of the norm on tuples of geometric twisted traces, in target-source order. -/
def graph (u : Fin A.size → K) (v : Fin D.size → K) : Prop :=
  ∃ t, A.traces.value (N.chart.targetT (N.chart.ξPoints t) * N.chart.e') = u ∧
    D.traces.value (N.chart.sourceT t * N.chart.e) = v

omit [CharZero F] in
theorem graph_of_related {x : rationalPoints (geometricGroup G)}
    {y : rationalPoints (geometricGroup H)} (h : N.chart.Related y x) :
    graph N D A (A.traces.value y) (D.traces.value x) := by
  obtain ⟨t, a, b, rfl, rfl⟩ := h
  exact ⟨t, funext fun i => ((A.traces.test i).conj _ _).symm,
    funext fun i => ((D.traces.test i).conj _ _).symm⟩

include hθ in
theorem graph_lift {y : rationalPoints (geometricGroup H)}
    (hy : TwistedTrace.ClosedOrbit (geometricTwist θ) y) {v : Fin D.size → K}
    (h : graph N D A (A.traces.value y) v) :
    ∃ t, N.chart.Related y (N.chart.sourceT t * N.chart.e) ∧
      D.traces.value (N.chart.sourceT t * N.chart.e) = v := by
  have hH := N.chart.Q.isConnectedReductive
  have := hH.smooth
  have : IsAffine (geometricGroup H).X.left := isAffine_of_isAffineHom (geometricGroup H).X.hom
  obtain ⟨t, ht, hv⟩ := h
  obtain ⟨b, hb⟩ := (A.traces.eq_iff_conj hH
    (closed_torus N.chart.targetIdentity hθ (N.chart.ξPoints t)) hy).mp ht
  exact ⟨t, ⟨t, 1, b, twistedSpace_conj_one _ _, hb⟩, hv⟩

include ha hθ in
theorem graph_iff {x : rationalPoints (geometricGroup G)} {y : rationalPoints (geometricGroup H)}
    (hx : TwistedTrace.ClosedOrbit (geometricTwist α) x)
    (hy : TwistedTrace.ClosedOrbit (geometricTwist θ) y) :
    graph N D A (A.traces.value y) (D.traces.value x) ↔ N.chart.Related y x := by
  refine ⟨fun h => ?_, graph_of_related N D A⟩
  obtain ⟨t, ⟨s, a, b, hs, hb⟩, hv⟩ := graph_lift N D A hθ hy h
  have hG := N.chart.P.isConnectedReductive
  have := hG.smooth
  have : IsAffine (geometricGroup G).X.left := isAffine_of_isAffineHom (geometricGroup G).X.hom
  obtain ⟨g, hg⟩ := (D.traces.eq_iff_conj hG (closed_torus N.chart ha t) hx).mp hv
  exact ⟨s, a * g, b, by rw [TwistedSpace.conj_mul, hs, hg], hb⟩

include hθ in
theorem functional {u : Fin A.size → K} {v w : Fin D.size → K}
    (hv : graph N D A u v) (hw : graph N D A u w) : v = w := by
  obtain ⟨t, rfl, rfl⟩ := hv
  obtain ⟨s, hs, rfl⟩ := graph_lift N D A hθ
    (closed_torus N.chart.targetIdentity hθ (N.chart.ξPoints t)) hw
  obtain ⟨g, hg⟩ := normClass _ _ _ _ N.chart N.weyl _ (N.chart.sourceT t * N.chart.e) _
    ⟨t, 1, 1, twistedSpace_conj_one _ _, twistedSpace_conj_one _ _⟩ hs
  rw [← hg]
  exact funext fun i => ((D.traces.test i).conj _ _).symm

include hθ in
theorem existsUnique_graph {δ : rationalPoints H} (hδ : TwistedSemisimple θ δ) :
    ∃! v, graph N D A (A.value δ) v := by
  obtain ⟨t, ht⟩ := N.target_parameter hδ
  have h := graph_of_related N D A ht
  change ∃! v, graph N D A (A.traces.value (GaloisPointComparison.rationalExtend F K H δ)) v
  rw [rationalExtend_eq_baseChangeBasePoint]
  exact ⟨_, h, fun _ hv => functional N D A hθ hv h⟩

include ha hθ in
theorem target_iff (hH : IsConnectedReductive H) {p : rationalPoints (geometricGroup G)}
    (hp : TwistedTrace.ClosedOrbit (geometricTwist α) p)
    {δ : rationalPoints H} (hδ : TwistedSemisimple θ δ) :
    δ ∈ target N p ↔ graph N D A (A.value δ) (D.traces.value p) := by
  have hc := TwistedTrace.Coordinates.closed hH hθ hδ
  rw [rationalExtend_eq_baseChangeBasePoint] at hc
  change _ ↔ graph N D A (A.traces.value (GaloisPointComparison.rationalExtend F K H δ)) _
  rw [rationalExtend_eq_baseChangeBasePoint, graph_iff N D A ha hθ hp hc]
  exact and_iff_right hδ

end Langlands.Endoscopy.GeometricTransfer.GeometricNorm
