import Langlands.Global.HermitianAxisChange
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The induced operation on levels of the corrected frame coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open Langlands.Shimura Set MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace Langlands.Global.WeilSiegel

/-- A continuous additive automorphism stabilizing a nonempty compact open set
preserves every additive Haar measure. -/
theorem measurePreserving_of_bijOn_compactOpen {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    (F : G ≃ₜ+ G) {U : Set G} (hc : IsCompact U) (ho : IsOpen U) (hn : U.Nonempty)
    (hb : BijOn F U U) : MeasurePreserving F μ μ := by
  let L : PositiveCompacts G := ⟨⟨U,hc⟩,ho.interior_eq.symm ▸ hn⟩
  let : LocallyCompactSpace G := L.locallyCompactSpace_of_addGroup
  have : (μ.map F).IsAddHaarMeasure := F.isAddHaarMeasure_map μ
  have hp : F ⁻¹' U = U := by
    refine (congrArg (fun A => F ⁻¹' A) hb.image_eq.symm).trans ?_
    exact preimage_image_eq _ F.injective
  have he : μ.map F L = μ L := (map_apply F.continuous.measurable hc.measurableSet).trans
    (congrArg μ hp)
  exact ⟨F.continuous.measurable,(addHaarMeasure_unique (μ.map F) L).trans
    ((congrArg (· • addHaarMeasure L) he).trans (addHaarMeasure_unique μ L).symm)⟩

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
local notation "V" => (D × D × D)

namespace FrameAxis
variable (s : FrameAxis) (σ : AlgebraInvolution R D) (b : Dˣ)

/-- The additive automorphism of levels induced by the right factor. -/
def twistLevel : D ≃+ D where
  toFun x := σ (↑(s.rightFactor b) : D) * x * (↑(s.rightFactor b) : D)
  invFun x := σ (↑(s.rightFactor b)⁻¹ : D) * x * (↑(s.rightFactor b)⁻¹ : D)
  left_inv x := by
    dsimp only
    rw [← mul_assoc,← mul_assoc,← σ.apply_mul,Units.mul_inv,σ.apply_one,one_mul,
      mul_assoc,Units.mul_inv,mul_one]
  right_inv x := by
    dsimp only
    rw [← mul_assoc,← mul_assoc,← σ.apply_mul,Units.inv_mul,σ.apply_one,one_mul,
      mul_assoc,Units.inv_mul,mul_one]
  map_add' x y := by rw [mul_add,add_mul]

theorem twistLevel_apply (x : D) : s.twistLevel σ b x = σ (↑(s.rightFactor b) : D) * x * (↑(s.rightFactor b) : D) := rfl

theorem twistLevel_symm (x : D) : (s.twistLevel σ b).symm x = s.twistLevel σ b⁻¹ x := by
  rw [twistLevel_apply,rightFactor_inv]; rfl

theorem twistLevel_adjoint (x : D) : σ (s.twistLevel σ b x) = s.twistLevel σ b (σ x) := by
  rw [twistLevel_apply,twistLevel_apply,σ.apply_mul,σ.apply_mul,σ.apply_apply,mul_assoc]

theorem coord_twistCube (x : V) : s.coord (s.twistCube σ b x) = s.twistLevel σ b (s.coord x) := by
  rw [twistCube_apply,twistLevel_apply]
  cases s <;> simp [coord,rightFactor,frameRight]

variable [TopologicalSpace D] [IsTopologicalRing D]

theorem continuous_twistLevel : Continuous (s.twistLevel σ b) := by
  simp_rw [show ⇑(s.twistLevel σ b) = fun x => σ (↑(s.rightFactor b) : D) * x * (↑(s.rightFactor b) : D) from rfl]; fun_prop

theorem continuous_twistCube : Continuous (s.twistCube σ b) := by
  have he : ⇑(s.twistCube σ b) = fun x => frameRight (↑(s.rightFactor b) : D) (σ (↑b⁻¹ : D) * x.1,x.2) :=
    funext (s.twistCube_apply σ b)
  rw [he]; unfold frameRight; dsimp; fun_prop

/-- The change of corrected displacement as an additive homeomorphism. -/
def twistCubeHomeomorph : V ≃ₜ+ V where
  toAddEquiv := s.twistCube σ b
  continuous_toFun := s.continuous_twistCube σ b
  continuous_invFun := by
    have he : ⇑(s.twistCube σ b).symm = s.twistCube σ b⁻¹ := by
      ext x : 1
      apply (s.twistCube σ b).injective
      rw [AddEquiv.apply_symm_apply]
      simpa only [inv_inv] using (s.twistCube_inv σ b⁻¹ x).symm
    change Continuous (s.twistCube σ b).symm
    exact he.symm ▸ s.continuous_twistCube σ b⁻¹

end FrameAxis

namespace IsComplementFrameTwist
variable {σ : AlgebraInvolution R D} {a d b : Dˣ} {e : R} {I : AddSubgroup D}
    (h : IsComplementFrameTwist σ a d b e I) (s : FrameAxis)
local notation "p" => (1-e)
include h

theorem deviation_twistCube (x : V) :
    s.deviation σ d e (s.twistCube σ b x) = s.twistLevel σ b (s.deviation σ a e x) := by
  rw [FrameAxis.deviation,FrameAxis.deviation,map_add,map_add,s.coord_twistCube,
    s.twistLevel_adjoint,framePair_smul_idempotent σ _ h.idem_compl,
    framePair_smul_idempotent σ _ h.idem_compl]
  congr 1
  let y : V := (σ (↑b⁻¹ : D) * x.1,x.2)
  have ht : p • framePair σ (↑d⁻¹ : D) y y = p • framePair σ (↑a⁻¹ : D) x x := by
    have hb : p • ((↑b⁻¹ : D) * ((↑d⁻¹ : D) * σ (↑b⁻¹ : D))) = p • (↑a⁻¹ : D) := by
      rw [← mul_smul_comm,h.coeff_inv,mul_smul_comm,← mul_assoc,b.inv_mul,one_mul]
    have hr := congrArg (fun z => σ x.1 * z * x.1) hb
    simp only [mul_smul_comm,smul_mul_assoc,mul_assoc] at hr
    simp only [y,framePair,σ.apply_mul,σ.apply_apply,smul_add,mul_assoc,hr]
  rw [s.twistCube_apply,framePair_right_left,framePair_right_right,
    s.twistLevel_apply,← ht,mul_smul_comm,smul_mul_assoc,mul_assoc]

variable (H : IsFrameCongruenceLevel σ a.val I) (K : IsFrameCongruenceLevel σ d.val I)
include H

theorem maps_level : MapsTo (s.twistLevel σ b) I I := by
  intro x hx
  rw [s.twistLevel_apply]
  cases s
  · exact h.rightInv (h.adjoint_rightInv H hx)
  · simpa [FrameAxis.rightFactor] using hx

include K

theorem level_mem_iff (x : D) : s.twistLevel σ b x ∈ I ↔ x ∈ I := by
  refine ⟨fun hx => ?_,fun hx => h.maps_level s H hx⟩
  have ht := h.symm.maps_level s K hx
  rwa [← s.twistLevel_symm,AddEquiv.symm_apply_apply] at ht

variable [TopologicalSpace D] [IsTopologicalRing D] [T2Space D] [SecondCountableTopology D]
    [MeasurableSpace D] [BorelSpace D]

theorem measurePreserving_cube (μ : Measure V) [μ.IsAddHaarMeasure]
    (hc : IsCompact (I : Set D)) (ho : IsOpen (I : Set D)) :
    MeasurePreserving (s.twistCube σ b) (μ.restrict (frameCube I)) (μ.restrict (frameCube I)) := by
  let F := s.twistCubeHomeomorph σ b
  have hb : BijOn F (frameCube I) (frameCube I) := h.bijOn_cube s H K
  have hm := measurePreserving_of_bijOn_compactOpen μ F (hc.prod (hc.prod hc))
    (ho.prod (ho.prod ho)) ⟨0,(frameCube I).zero_mem⟩ hb
  have he : F ⁻¹' (frameCube I : Set V) = frameCube I :=
    (congrArg (fun A => F ⁻¹' A) hb.image_eq.symm).trans (preimage_image_eq _ F.injective)
  have hr := hm.restrict_preimage (hc.prod (hc.prod hc)).measurableSet
  change MeasurePreserving F (μ.restrict (F ⁻¹' (frameCube I : Set V))) (μ.restrict (frameCube I)) at hr
  rw [he] at hr
  exact hr

end IsComplementFrameTwist
end Langlands.Global.WeilSiegel
