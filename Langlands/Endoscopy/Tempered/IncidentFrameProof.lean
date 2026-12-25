import Langlands.Endoscopy.Tempered.IncidentFrameStatement
import Langlands.Endoscopy.Tempered.StabilizerFrameProof

/-! # Transport of a centralizer along the dilated orbit -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered

theorem incidentFrame : IncidentFrameStatement := by
  intro F _ _ _ _ _ _ G _ _ _ _ _ μ Y _ _ _ _ R _ _ _ _ B _ _ _ _ _ _ db _
    T i ρ e C x u L hi he he0 hexp ha hinj hc hcent hcoord hcl
  have hnear : ∀ᶠ w in 𝓝 x, Function.Injective (C w) :=
    hc.tendsto.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hinj)
  obtain ⟨_, ⟨⟨n, g⟩, rfl⟩, hw, hz⟩ :=
    ((mem_closure_iff_frequently.mp hcl).and_eventually (hnear.and hcent)).exists
  let w := u n • (g⁻¹ • T.x)
  have hinj' : Function.Injective (C T.x) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (L n).surjective a
    obtain ⟨b, rfl⟩ := (L n).surjective b
    rw [← hcoord n g, ← hcoord n g] at hab
    exact congrArg (L n) (hw (MulAction.injective g hab))
  have hconj (a : G) (z y : Y) (h : Commute (i z) (i y)) :
      Commute (i (a • z)) (i (a • y)) := by
    rw [ha, ha]
    exact h.map (MulSemiringAction.toAlgEquiv F R (ConjAct.toConjAct (ρ.toHomUnits a)))
  have heq (z : Y) : Commute (i z) (i T.x) ↔ z ∈ (C T.x).range := by
    have hmul (y : Y) : Commute (i y) (i w) ↔ Commute (i y) (i (g⁻¹ • T.x)) := by
      change Commute (i y) (i ((u n : F) • (g⁻¹ • T.x))) ↔ _
      rw [map_smul]
      exact Commute.smul_right_iff (g := u n)
    constructor
    · intro h
      obtain ⟨b, hb⟩ := (hz _).mp ((hmul _).mpr (hconj _ _ _ h))
      refine ⟨L n b, (hcoord n g b).symm.trans ?_⟩
      change C (u n • (g⁻¹ • T.x)) b = g⁻¹ • z at hb
      rw [hb, smul_inv_smul]
    · rintro ⟨b, rfl⟩
      obtain ⟨b, rfl⟩ := (L n).surjective b
      have hh := hconj g (C w b) _ ((hmul _).mp ((hz _).mpr ⟨b, rfl⟩))
      rw [smul_inv_smul] at hh
      change Commute (i (C T.x (L n b))) (i T.x)
      rw [← hcoord n g]
      exact hh
  refine ⟨hinj', heq, ?_, stabilizerFrame db T i ρ e (C T.x) hi he he0 hexp
    (fun g => ha g T.x) hinj' heq⟩
  intro d hd
  have hker : LinearMap.ker d = (C T.x).range := by
    ext z
    rw [LinearMap.mem_ker, ← hi.injective.eq_iff, hd, map_zero, sub_eq_zero, eq_comm,
      ← commute_iff_eq, heq]
  have hr := (LinearMap.ker d).finrank_quotient_add_finrank
  rwa [hker, LinearMap.finrank_range_of_inj (f := (C T.x).toLinearMap) hinj', ← hker] at hr

end Langlands.Endoscopy.Tempered
