import Langlands.Endoscopy.GlobalPacket.Exhaustion.AdelicModels

/-! # Realizing the smooth models and forming their restricted products -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe v p r w
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

theorem adelicModels : AdelicModelsStatement.{v,p,r,w} := by
  intro hsm hact hr hp hf hu hs hop hl hrng hb ht F _ _ X _ _ D hc B _ Irr C U S₀ L
  have h (p : FinitePlace F) (a : (C (.inr p)).Occ) :=
    hsm (L.fin p a).ρ (L.fin p a).admissible (L.fin p a).unitary (X.U.K p)
  choose R j hR using h
  let Q : ∀ i : Place F, (C i).Occ → LocalAction.{w} (PlaceGroupPoints F X.G i)
    | .inl i => L.arch i
    | .inr p => R p
  let P : AdmissibleFactors.{r,w} X S₀ U := {
    R := Q
    infinite := L.admissible
    finite := fun p a W => ((hR p a).2.2.2.1 W).2
    spherical := fun p h₀ a ha => (hR p a).2.2.2.2.1 (L.line p h₀ a ha)
    vanishing := by
      intro p h₀ a ha
      change (R p a).fixed (X.U.K p).toSubgroup = ⊥
      rw [((hR p a).2.2.2.1 (X.U.K p)).1,L.zero p h₀ a ha,Submodule.map_bot] }
  refine ⟨P,⟨fun _ _ => rfl, ?_⟩,?_⟩
  · intro p a
    obtain ⟨hi,hd,he,hfix,_,htr⟩ := hR p a
    exact ⟨j p a,hi,hd,he,fun W => (hfix W).1,fun m _ f => (htr m f).2.2⟩
  · intro σ T
    obtain ⟨N,_⟩ := (hs hc S₀ (fun _ => Measure.haar) (fun _ _ => inferInstance)).1
    have H := hact hr hp hf hu hs D hc P N T (hop hl hrng hb ht D P N T)
    exact Classical.axiomOfChoice (fun i : RestrictedOccurrences (P := C) U => H i.val.occ i.property)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
