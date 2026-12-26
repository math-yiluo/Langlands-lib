import Langlands.Endoscopy.CoTempered.MixedAmbientFamily

/-! # The ambient comparison inputs of case (c) from a hatted family: proof -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open PacketTable PrincipalCuts
open MixedKeyRows
universe u g r i o w t v k a l uc ul n

namespace MixedAmbientFamily

set_option maxHeartbeats 1600000 in
/-- `HattedAmbientStatement`: the row data at `0` and `s₁` are those of the hatted family
`Y₀` and of `Y₀` without its last member, glued with the given row data at the other labels;
the total characters come from `HattedTraceStatement`. -/
theorem hattedAmbient : HattedAmbientStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} := by
  intro hT hS hR hO V _ _ K B J Λ S R W _ ok c C dual hρ hg x y p X L E m τ hτ hτc hA Y₀ h₀
    degree₀ degree₁ gl₀ gl₀' gl₁ gl₁' key₀ key₁ other
  obtain ⟨hs⟩ := shape hS τ hτ hτc hA Y₀
  have hd := h₀.2.1
  obtain ⟨r₀, he₀, hr₀⟩ := L.exists_rowsAt 0 Y₀.X
    (exists_rowPair_whole L.σ L.hσ L.continuous L.split L.ψW L.invariant L.cor L.full Y₀ J
      hR hO hd hs degree₀ gl₀ gl₀') key₀
  obtain ⟨r₁, he₁, hr₁⟩ := L.exists_rowsAt L.s₁ (fun j : Fin Y₀.m => Y₀.X j.castSucc)
    (exists_rowPair_plus L.σ L.hσ L.continuous L.split L.ψW L.invariant L.cor L.full Y₀ J
      hR hO hd hs degree₁ gl₁ gl₁') key₁
  refine ⟨L.toAmbient E (L.glue r₀ r₁ other) (fun Y hY => ?_) (fun Y hY => ?_), rfl, rfl,
    ?_, ?_⟩
  · rw [L.glue_zero]
    exact hr₀ _ (MixedComponentScalarInputs.sameTrace_hatted hT Y₀.X Y₀ h₀
      (fun _ _ _ => rfl) Y hY)
  · rw [L.glue_s₁]
    exact hr₁ _ (MixedComponentScalarInputs.sameTrace_hatted_castSucc hT _ Y₀ h₀
      (fun _ _ _ => rfl) Y hY)
  · show HEq (L.glue r₀ r₁ other 0).family Y₀.X
    rw [L.glue_zero]
    exact he₀
  · show HEq (L.glue r₀ r₁ other L.s₁).family (fun j : Fin Y₀.m => Y₀.X j.castSucc)
    rw [L.glue_s₁]
    exact he₁

end MixedAmbientFamily

end Langlands.Endoscopy.CoTempered
