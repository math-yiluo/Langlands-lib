import Langlands.Endoscopy.SimultaneousTransfer.MatchingVolume
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerTransition

/-! # Neutral volume comparison for every matching Levi row -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.SourceLevi
open Langlands.GroupScheme
open scoped PointInstances
open private chart_group from Langlands.Endoscopy.SimultaneousTransfer.NormalizerRows

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {Y V : StableSpace F}
  (L : SourceLevi X M) (n : L.rationalNormalizer)

theorem regularNeutral_inverse (q : Regular M.α) (x : neutralPoints (M.D.model q).i) :
    (L.normalizerIso n).points (L.regularNeutral n q x).val = x.val := by
  have h := chart_group L n⁻¹ (L.regularNeutral n q x).val
  rw [inv_inv] at h
  rw [h]
  exact (L.groupMap n).symm_apply_apply x.val

variable [CharZero F] (A : LocalMatching M Y) (a : LocalMatching M V) (I : ChartIso Y.θ V.θ)
  (align : (L.normalizerIso n).Aligns I A.N a.N) (volumes : I.Volumes Y.S V.S)

include align volumes in
/-- Transfer both matching normalizations across the same target chart.
Regularity in the ambient group is unnecessary. -/
theorem regularVolume_match (ε : Regular V.φ) (q : Regular M.α) (hq : q.val ∈ a.N.locus V.E ε) :
    L.RegularVolume n q := by
  obtain ⟨z, hz⟩ := I.mapEquiv.surjective (V.E.project ε.val)
  obtain ⟨x, rfl⟩ := Y.E.project_surjective z
  change I.map (Y.E.project x) = V.E.project ε.val at hz
  have hs : a.N.Strong (V.E.project ε.val) := hq.1
  have hx := (align.strong (Y.E.project x)).mpr (hz.symm ▸ hs)
  let δ : Regular Y.φ := ⟨x, Y.E.regular_of_strong A.N hx⟩
  have paired : I.paired Y.E V.E δ ε :=
    ⟨hz, A.N.target_regular Y.E.downstairs.isConnectedReductive hx⟩
  have moved : (L.normalizerIso n).map (L.regularRow n q).val = q.val := L.normalizerIso_point n _
  have hp : (L.regularRow n q).val ∈ A.N.locus Y.E δ :=
    (align.locus paired _).mpr (moved.symm ▸ hq)
  obtain ⟨f⟩ := A.neutralMap (p := L.regularRow n q) hp
  obtain ⟨g⟩ := a.neutralMap (p := q) hq
  exact f.volume g align moved paired.1 (L.regularNeutral n q) (L.regularNeutral_inverse n q) volumes

/-- Construct the full chart comparison from target volume data and the
norm, character and cycle comparisons. -/
def ChartComparison.ofTarget (character : TransitionCharacter Y.S V.S I)
    (kernel : character.JointKernel)
    (compare : character.Compares A.A a.A (L.normalizerIso n).mapEquiv)
    (align : (L.normalizerIso n).Aligns I A.N a.N) (volumes : I.Volumes Y.S V.S) :
    L.ChartComparison n A a where
  I := I
  align := align
  character := character
  kernel := kernel
  compare := compare
  volumes := volumes
  volume ε q hq _ := L.regularVolume_match n A a I align volumes ε q hq

end Langlands.Endoscopy.SimultaneousTransfer.SourceLevi
