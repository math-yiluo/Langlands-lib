import Langlands.Endoscopy.SimultaneousTransfer.NormCentralizerTransport
import Langlands.Endoscopy.SimultaneousTransfer.LocalVolume
import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates

/-! # Local measure transfer and the normalization of a source chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalMatching
open Langlands.GroupScheme
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y V : StableSpace F}
  (A : LocalMatching X Y) (a : LocalMatching X V)

/-- The part of the matching measure comparison used on a row. -/
structure NeutralMap (δ : Regular Y.φ) (p : Regular X.α) where
  f : neutralPoints (X.D.model p).i →* neutralPoints (Y.S.projection δ).i
  continuous : Continuous f
  graph : ∀ h, A.N.CentralizerPair (Y.E.project δ.val) p.val h.val (f h).val
  localVolume : LocalVolume f (X.D.neutral p).dh (Y.S.measures δ).dh

variable {δ : Regular Y.φ} {ε : Regular V.φ} {p q : Regular X.α}

theorem neutralMap (hp : p.val ∈ A.N.locus Y.E δ) : Nonempty (A.NeutralMap δ p) := by
  obtain ⟨f, t, x, y, hx, hy, hxy, _, hf, _, U, ho, hu, hi, hmeas⟩ :=
    A.measures.transfer δ p hp
  refine ⟨f, hf, ?_, LocalVolume.of_restrict hf ho hu hi hmeas⟩
  intro h
  obtain ⟨s, hs, hr⟩ := hxy h
  exact ⟨t, x, y, hx, hy, s, hs, hr⟩

namespace NeutralMap
variable [CharZero F] {A a}

theorem unique (f g : A.NeutralMap δ p) : f.f = g.f := by
  ext x : 1
  exact Subtype.ext (NormData.CentralizerPair.unique (X.D.model p) (f.graph x) (g.graph x))

variable {L : ChartIso X.α X.α} {I : ChartIso Y.θ V.θ}
  (f : A.NeutralMap δ p) (g : a.NeutralMap ε q) (h : L.Aligns I A.N a.N)
  (hp : L.map p.val = q.val) (hd : I.map (Y.E.project δ.val) = V.E.project ε.val)
  (e : neutralPoints (X.D.model q).i ≃ₜ* neutralPoints (X.D.model p).i)
  (he : ∀ x, L.points (e x).val = x.val)

include h hp he in
theorem square (x : neutralPoints (X.D.model q).i) :
    I.neutralEquiv Y.S V.S hd (f.f (e x)) = g.f x := by
  have hc := MW.LeviNorm.Aligned.rationalCentralizerPair
    (show MW.LeviNorm.Aligned L.normInclusion I.normInclusion A.N.chart a.N.chart from h)
    (f.graph (e x))
  change a.N.CentralizerPair (I.map (Y.E.project δ.val)) (L.map p.val) (L.points (e x).val)
    (I.points (f.f (e x)).val) at hc
  rw [hd, hp, he] at hc
  exact Subtype.ext (NormData.CentralizerPair.unique (X.D.model q) hc (g.graph x))

include f g h hp hd he in
theorem volume (hv : I.Volumes Y.S V.S) :
    ChartIso.Volume e (X.D.neutral q).dh (X.D.neutral p).dh := by
  let : LocallyCompactSpace (neutralPoints (X.D.model p).i) :=
    (X.D.neutral p).closed.locallyCompactSpace
  let : LocallyCompactSpace (neutralPoints (V.S.projection ε).i) :=
    (V.S.measures ε).closed.locallyCompactSpace
  let : SecondCountableTopology (neutralPoints (V.S.projection ε).i) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact LocalVolume.compare e (I.neutralEquiv Y.S V.S hd) f.localVolume g.localVolume
    g.continuous (hv.neutral δ ε hd).preserving (f.square g h hp hd e he)

end NeutralMap
end Langlands.Endoscopy.SimultaneousTransfer.LocalMatching
