import Langlands.Representation.RealReductive.CompactFlagSectionsStatement

open Langlands.LinearLieGroup NormedSpace Topology Filter Set Metric

set_option autoImplicit false

namespace Langlands.RealReductive

universe u

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A]

namespace FlagSections

variable {G K P : Subgroup Aˣ}

private theorem local_factor (hG : IsClosed (G : Set Aˣ)) (hP : IsClosed (P : Set Aˣ))
    (hPG : P ≤ G) (W : Submodule ℝ A) (hw : W ≤ lieSubmodule G hG)
    (hs : lieSubmodule G hG ≤ W ⊔ lieSubmodule P hP) :
    ∃ (O : Set A) (α : A → A), IsOpen O ∧ 1 ∈ O ∧ ContDiffOn ℝ 1 α O ∧
      (∀ y, α y ∈ W) ∧ ∀ y ∈ G, (y : A) ∈ O → ∃ p ∈ P, expUnit A (α y) * p = y := by
  obtain ⟨W', hW', hsup, _, hd⟩ := exists_inf_complement W (lieSubmodule P hP)
  have he : lieSubmodule G hG ≤ W' ⊔ lieSubmodule P hP :=
    hs.trans (sup_le (hsup.trans (sup_le_sup_left inf_le_right _)) le_sup_right)
  obtain ⟨O, α, β, ho, h1, ha, _, hab, hf⟩ := (isExpLieAlgebra_of_isClosed G hG).exists_exp_mul_exp
    (hW'.trans hw) (lieSubmodule_mono hG hP hPG) he hd
  refine ⟨O, α, ho, h1, ha.of_le (by simp), fun y => hW' (hab y).1, fun y hy h => ?_⟩
  exact ⟨expUnit A (β y), (isExpLieAlgebra_of_isClosed P hP).expUnit_mem _ (hab _).2,
    Units.ext (hf y hy h)⟩

private theorem compact_factor (hG : IsClosed (G : Set Aˣ)) (hK : IsCompact (K : Set Aˣ))
    (hP : IsClosed (P : Set Aˣ)) (hKG : K ≤ G) (hPG : P ≤ G)
    (hs : lieSubmodule G hG ≤ lieSubmodule K hK.isClosed ⊔ lieSubmodule P hP)
    (g : G) (hg : g ∈ connectedComponent (1 : G)) :
    ∃ k : K, ∃ p ∈ P, (k : Aˣ) * p = g.val := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T := {y : G | ∃ k : K, ∃ p ∈ P, (k : Aˣ) * p = y.val}
  have ht : IsClosed T := by
    let f := fun z : K × G => (z.1.val)⁻¹ * z.2.val
    have he : T = Prod.snd '' (f ⁻¹' (P : Set Aˣ)) := by
      ext y
      constructor
      · rintro ⟨k,p,hp,h⟩
        exact ⟨(k,y), show (k : Aˣ)⁻¹ * y.val ∈ P by rw [← h, inv_mul_cancel_left]; exact hp, rfl⟩
      · rintro ⟨⟨k,z⟩, h, rfl⟩
        exact ⟨k, _, h, mul_inv_cancel_left _ _⟩
    rw [he]
    exact isClosedMap_snd_of_compactSpace _ (hP.preimage (show Continuous f by unfold f; fun_prop))
  have ho : IsOpen T := by
    obtain ⟨O, α, hO, h1, _, hα, hf⟩ := local_factor hG hP hPG _
      (lieSubmodule_mono hG hK.isClosed hKG) hs
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨k,p,hp,hy⟩
    let L := fun z : G => (k : Aˣ)⁻¹ * z.val * p⁻¹
    have hc : Continuous L := by unfold L; fun_prop
    have hL : L y = 1 := by unfold L; rw [← hy, inv_mul_cancel_left, mul_inv_cancel]
    have he : ∀ᶠ z in 𝓝 y, (L z : A) ∈ O :=
      ((Units.continuous_val.comp hc).continuousAt).eventually
        (hO.eventually_mem (by simpa only [Function.comp_apply, hL, Units.val_one] using h1))
    filter_upwards [he] with z hz
    obtain ⟨p', hp', heq⟩ := hf (L z)
      (G.mul_mem (G.mul_mem (G.inv_mem (hKG k.property)) z.property) (G.inv_mem (hPG hp))) hz
    have hm := (isExpLieAlgebra_of_isClosed K hK.isClosed).expUnit_mem _ (hα (L z))
    refine ⟨⟨k.val * expUnit A (α (L z)), K.mul_mem k.property hm⟩, p' * p, P.mul_mem hp' hp, ?_⟩
    change (k.val * expUnit A (α (L z))) * (p' * p) = z.val
    rw [mul_assoc, ← mul_assoc (expUnit _ _), heq]
    simp [L]
  exact (show IsClopen T from ⟨ht, ho⟩).connectedComponent_subset
    (show (1 : G) ∈ T from ⟨1,1,P.one_mem,one_mul _⟩) hg

end FlagSections

open FlagSections

/-- Finitely many translates of bounded exponential representatives suffice
modulo the closed subgroup throughout the identity component. -/
theorem compactFlagSections (G K P : Subgroup Aˣ) : CompactFlagSectionsStatement G K P := by
  intro hG hK hP hKG hPG hs W hw hsup
  obtain ⟨O, α, hO, h1, ha, hα, hf⟩ := local_factor hG hP hPG W hw hsup
  have hc : ContinuousAt α 1 := (ha.contDiffAt (hO.mem_nhds h1)).continuousAt
  obtain ⟨U, hU, hUo, hU1⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hO.mem_nhds h1) (hc.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)))
  let V := fun k : K => (fun x : Aˣ => (↑(k.val⁻¹ * x) : A)) ⁻¹' U
  have hv : ∀ k, IsOpen (V k) := fun k => hUo.preimage
    (Units.continuous_val.comp (continuous_const.mul continuous_id))
  obtain ⟨s,hcover⟩ := hK.elim_finite_subcover V hv (by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩
    change (↑(x⁻¹ * x) : A) ∈ U
    rwa [inv_mul_cancel, Units.val_one])
  have := FiniteDimensional.proper ℝ A
  refine ⟨s, closedBall (α 1) 1, isCompact_closedBall _ _, fun g hg => ?_⟩
  obtain ⟨q,p,hp,hgq⟩ := compact_factor hG hK hP hKG hPG hs g hg
  obtain ⟨k,hk,hq⟩ := mem_iUnion₂.mp (hcover q.property)
  let L := fun x : A => (↑(k.val⁻¹) : A) * x * (↑(p⁻¹) : A)
  have hl : ContDiff ℝ 1 L := (contDiff_const.mul contDiff_id).mul contDiff_const
  have hmem : L (g.val : A) ∈ U := by
    unfold L
    rw [← hgq, ← Units.val_mul, ← Units.val_mul, mul_assoc, mul_inv_cancel_right]
    exact hq
  obtain ⟨ho, hb⟩ := hU hmem
  refine ⟨k, hk, α ∘ L, (ha.contDiffAt (hO.mem_nhds ho)).comp _ hl.contDiffAt,
    ball_subset_closedBall hb, ?_⟩
  have he : ∀ᶠ y in 𝓝 g, L (y.val : A) ∈ O :=
    (hl.continuous.comp (Units.continuous_val.comp continuous_subtype_val)).continuousAt.eventually
      (hO.eventually_mem ho)
  filter_upwards [he] with y hy
  refine ⟨hα _, ?_⟩
  obtain ⟨p',hp',heq⟩ := hf (k.val⁻¹ * y.val * p⁻¹)
    (G.mul_mem (G.mul_mem (G.inv_mem (hKG k.property)) y.property) (G.inv_mem (hPG hp))) hy
  refine ⟨p' * p, P.mul_mem hp' hp, ?_⟩
  change k.val * expUnit A (α (↑(k.val⁻¹ * y.val * p⁻¹) : A)) * (p' * p) = _
  rw [mul_assoc, ← mul_assoc (expUnit _ _), heq]
  simp

end Langlands.RealReductive
