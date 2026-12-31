import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceProducts

/-! # Reading the packet products from the local slice operators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeData
open Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe v p r g d w

theorem sliceProducts : SliceProductsStatement.{v,p,r,g,d,w} := by
  intro hs F _ _ X _ _ hc σ O S₀ P N A h j M trace ht
  refine ⟨sliceUnits X, slicePlaces S₀, N, ?_⟩
  intro i
  let a := i.val.occ
  obtain ⟨hpb,R,B,hB,hd⟩ := h i
  refine ⟨P.factors a hpb, R, fun v => (P.R v (a v)).ρ, B, hB, fun _ _ => rfl,
    hpb.outside, hd j, ?_⟩
  intro b hb
  obtain ⟨u,hu⟩ := (hs hc S₀ N.localMeasure (fun i _ => N.local_isHaar i)).2 N σ A j b hb
  obtain ⟨hi,hm,hproj,hz,htrace⟩ := ht.2 b hb u hu
  let f := sliceFactors X σ (A.S j) u (A.v j)
  refine ⟨f, fun v => P.op N v (a v) (f v), hu, fun v => hi v (a v), ?_,
    fun v hv => hproj v hv (a v), fun v hv => hz v hv (a v), htrace _, ?_⟩
  · intro v hv
    have := ht.1 v (a v)
    apply Submodule.finiteDimensional_of_le (S₂ := M v (a v))
    rintro _ ⟨y,rfl⟩
    exact hm v hv (a v) y
  · intro p hp
    simp only [f, sliceFactors, ite_eq_left hp]
    rfl

end Langlands.Endoscopy.GlobalPacket.Exhaustion
