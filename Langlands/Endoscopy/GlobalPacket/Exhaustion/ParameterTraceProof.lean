import Langlands.Endoscopy.GlobalPacket.Exhaustion.ParameterTrace
import Langlands.Endoscopy.GlobalPacket.Exhaustion.FamilyTraceProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LevelCorrectionsProof

/-! # Comparing joint shell traces with the weighted packet series -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 7800000
open scoped CategoryTheory.MonObj Classical
open Filter Langlands.Global Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r u v w k v' p' r' g' d' w'

theorem parameterTrace : ParameterTraceStatement.{r,u,v,w,k,v',p',r',g',d',w'} := by
  intro F _ _ Idx A D X _ _ K ram I T S B P N d U E _ _ _ C n Φ O Y Z R Q A₀ M hY hM
  let J := Z.family Φ U.ordinary Y.W'
  have slice := HeckeParameterSlice.result Y U.realizes.1
  refine ⟨slice, fun f => ⟨?_, ?_⟩⟩
  · exact (heckeFamily.{0,0,0,0,0,0,0} heckeLevels familyProjection P.system J.datum J.ell J.σ
      U.admissible Q.symmetric).2.2.1 f
  · intro V hm
    obtain ⟨b, hb⟩ := f.property.2.2.2
    obtain ⟨L₀, hL₀, hl⟩ := (heckeLevels X.D X.U.K X.levels).2.1 b X.V
    filter_upwards [eventually_ge_atTop L₀, levelCorrections U Y Q A₀ hY V] with L hL hc
    have hv : X.V ⊆ L := hL₀.trans hL
    let l : X.Level L := ⟨f.val, (hl L hL).2 _ f.property hb⟩
    refine ⟨hv, ⟨l, rfl⟩, ?_⟩
    intro ψ dψ tr
    have he : tr = Φ.form id Y.W ψ f := by
      unfold tr
      rw [← hY.same]
      exact slice.value ψ f
    let ht := Y.traceable Q U.ordinary (Φ.t ψ) (Φ.c ψ)
    let z₀ := J.corrections ψ ht V
    refine ⟨?_, ⟨z₀, (hc ψ z₀).mpr rfl, fun z hz => (hc ψ z).mp hz⟩, ?_⟩
    · rw [he, ← hY.same]
      exact slice.pairs L hv ψ l
    · have hs : HasSum (FamilyTrace.term J M ψ V) (tr - z₀) := by
        rw [he]
        exact familyTrace J ψ ht Y.W M ((hY.simple Z R Q).2.1 ψ).2 hM f V hm
      intro z
      rw [hc ψ z]
      exact ⟨fun hz => by rw [hz]; exact hs, fun hz => sub_right_injective (hz.unique hs)⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
