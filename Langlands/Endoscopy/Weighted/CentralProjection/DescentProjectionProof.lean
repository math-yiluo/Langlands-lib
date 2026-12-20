import Langlands.Endoscopy.Weighted.CentralProjection.DescentProjection
import Langlands.Endoscopy.Weighted.CentralProjection.StableProjectionProof

/-! # Proof of the two stable comparisons in twisted descent -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme Nonstandard Module ValuativeRel

universe i v u w t t'

private theorem precomposeEquiv {X Y E : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup E] (e : X ≃+ Y) :
    Function.Bijective (fun y : Y →+ E => y.comp e.toAddMonoidHom) := by
  constructor
  · intro a b h
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact DFunLike.congr_fun h x
  · intro x
    refine ⟨x.comp e.symm.toAddMonoidHom, ?_⟩
    ext y
    exact congrArg x (e.symm_apply_apply y)

set_option maxHeartbeats 1000000 in
theorem descentProjection : DescentProjectionStatement.{i,v,u,w,t,t'} := by
  intro E _ _ K T x p _ hp hx Y Γ _ _ _ _ _ ρ hi N e hN he hfield D G B eT eM eG eH m
  have hr : finrank ℤ Y + 1 < p :=
    lt_of_le_of_lt (Nat.add_le_add_right (hN.trans (Nat.le_mul_of_pos_right N he)) 1) hfield
  obtain ⟨rD, rG, rB⟩ := descent_rank_bounds ρ hr D G B eM eG eH
  obtain ⟨hc, hf⟩ := descentValuation.{i,u,v,w} (E := E) p hp
  obtain ⟨hfixed, _, hpositive⟩ := hf ρ hi hr
  constructor
  · have hb : Function.Bijective (descentMap (E := E) ρ G eG) :=
      hfixed.comp ((precomposeEquiv (E := E) eG).comp (hc G rG).1)
    obtain ⟨v, hv⟩ := hb.2 (m.comp eM.toAddMonoidHom)
    exact ⟨v, hv, fun _ hw => hb.1 (hw.trans hv.symm)⟩
  intro v hv b
  let g := centralDifferential G E v
  have hs : Splits (centralPull G) g v.1 v.2 := fun _ => rfl
  have hm : Positive m := fun χ => hx (eT χ)
  obtain ⟨_, hg, hz, hd, hb, _, _⟩ :=
    hpositive D G B eM eG eH m g v.1 v.2 hv.symm hs hm
  refine ⟨hg, hz, hd, hb, ?_⟩
  intro W L
  obtain ⟨um, ub⟩ := (projectedUnit T x).2 p hp hx ρ hi hr D G B eT eM eG eH g
    v.1 v.2 hv.symm hs
  exact ⟨stableProjection_of_unit W hp rD um, stableProjection_of_unit L hp rB ub⟩

end Langlands.Endoscopy.Weighted.CentralProjection
