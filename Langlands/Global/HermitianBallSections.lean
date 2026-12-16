import Langlands.Global.HermitianBallPivot

/-! # Real frame orbit and stabilizer parametrizations -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
open Langlands.Shimura Module

namespace Langlands.Global.WeilSiegel
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (τ : AlgebraInvolution ℝ A) (a : A) (ha : τ a = a)
local notation "X" => (A × A × A)
local notation "U" => frameUnitary τ a
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (w : S →L[ℝ] A) (hw : ∀ z, τ (w z) = - w z)
    (u : S → frameLineGroup τ a)
local notation "E" => (S × A × A)
local notation "K" => (S × A × S)

/-- A section for the middle vector before translating the orbit. -/
def frameNullSection (v : E) : U := frameBallPivot τ a ha v.2.2 v.2.1 (w v.1) (hw v.1)

/-- A section for the first vector before translating the orbit. -/
def frameUnitSection (v : E) : U :=
  frameBallPivot τ a ha v.2.2 0 0 (by simp) * frameBallRadical τ a ha v.2.1 0 (by simp) *
    frameLineIsometry τ a (u v.1).val (u v.1).property

/-- The stabilizer parameters complementary to `frameNullSection`. -/
def frameNullParameters (v : K) : U :=
  frameBallRadical τ a ha v.2.1 (w v.2.2) (hw v.2.2) *
    frameLineIsometry τ a (u v.1).val (u v.1).property

/-- The stabilizer parameters complementary to `frameUnitSection`. -/
def framePlaneParameters (v : K) : U :=
  frameBallPivot τ a ha 0 v.2.1 (w v.1) (hw v.1) *
    frameBallRadical τ a ha 0 (w v.2.2) (hw v.2.2)

omit [FiniteDimensional ℝ A] in
theorem frameNullParameters_fixed (v : K) :
    (frameNullParameters τ a ha w hw u v).val (0,1,0) = (0,1,0) := by
  change (frameBallRadical τ a ha v.2.1 (w v.2.2) (hw v.2.2)).val
    ((u v.1).val.val * 0,1,0) = _
  simp [frameBallRadical_apply]

omit [FiniteDimensional ℝ A] in
theorem framePlaneParameters_fixed (v : K) :
    (framePlaneParameters τ a ha w hw v).val (1,0,0) = (1,0,0) := by
  change (frameBallPivot τ a ha 0 v.2.1 (w v.1) (hw v.1)).val
    ((frameBallRadical τ a ha 0 (w v.2.2) (hw v.2.2)).val (1,0,0)) = _
  simp [frameBallRadical_apply,frameBallPivot_apply]

/-- The line parameter starts at the identity with differential `l`. -/
def IsFrameLineVariation (l : S →L[ℝ] A) : Prop :=
  u 0 = 1 ∧ HasStrictFDerivAt (fun z => (u z).val.val) l 0

variable {u} {l : S →L[ℝ] A}

omit [FiniteDimensional ℝ A] in
private theorem line_variation_fst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsFrameLineVariation τ a u l) :
    HasFrameVariation (fun z : S × F => frameLineIsometry τ a (u z.1).val (u z.1).property)
      (fun z v => (l z.1 * v.1,0,0)) :=
  (hasFrameVariation_line τ a u h.1 l h.2).comp (ContinuousLinearMap.fst ℝ S F)

/-- Variation on the null orbit, in the order skew, middle and first. -/
theorem hasFrameVariation_nullSection :
    HasFrameVariation (frameNullSection τ a ha w hw)
      (fun z v => (z.2.2 * v.2.1,z.2.1 * v.2.1,
        (w z.1 * v.2.1 - τ z.2.2*a*v.1) - τ z.2.1*v.2.2)) :=
  hasFrameVariation_pivot τ a ha
    ((ContinuousLinearMap.snd ℝ A A).comp (ContinuousLinearMap.snd ℝ S (A × A)))
    ((ContinuousLinearMap.fst ℝ A A).comp (ContinuousLinearMap.snd ℝ S (A × A)))
    (w.comp (ContinuousLinearMap.fst ℝ S (A × A))) (fun z => hw z.1)

set_option maxHeartbeats 500000 in
/-- The line and the two off-diagonal entries vary on the coefficient orbit. -/
theorem hasFrameVariation_unitSection (h : IsFrameLineVariation τ a u l) :
    HasFrameVariation (frameUnitSection τ a ha u)
      (fun z v => (z.2.2 * v.2.1 + z.2.1 * v.2.2 + l z.1 * v.1,
        -(τ z.2.1*a*v.1),-(τ z.2.2*a*v.1))) := by
  have hx := hasFrameVariation_pivot τ a ha
    ((ContinuousLinearMap.snd ℝ A A).comp (ContinuousLinearMap.snd ℝ S (A × A))) 0 0 (by simp)
  have hp := hasFrameVariation_radical τ a ha
    ((ContinuousLinearMap.fst ℝ A A).comp (ContinuousLinearMap.snd ℝ S (A × A))) 0 (by simp)
  have hv := (hx.mul hp).mul (line_variation_fst τ a h)
  refine ⟨hv.one,fun v => ?_⟩
  obtain ⟨d,hd,he⟩ := hv.eval v
  refine ⟨d,hd,fun z => ?_⟩
  rw [he]
  simp [Prod.mk_add_mk]

set_option maxHeartbeats 500000 in
theorem hasFrameVariation_nullParameters (h : IsFrameLineVariation τ a u l) :
    HasFrameVariation (frameNullParameters τ a ha w hw u)
      (fun z v => (z.2.1 * v.2.2 + l z.1 * v.1,w z.2.2 * v.2.2 - τ z.2.1*a*v.1,0)) := by
  have hp := hasFrameVariation_radical τ a ha
    ((ContinuousLinearMap.fst ℝ A S).comp (ContinuousLinearMap.snd ℝ S (A × S)))
    (w.comp ((ContinuousLinearMap.snd ℝ A S).comp (ContinuousLinearMap.snd ℝ S (A × S))))
    (fun z => hw z.2.2)
  have hv := hp.mul (line_variation_fst τ a h)
  refine ⟨hv.one,fun v => ?_⟩
  obtain ⟨d,hd,he⟩ := hv.eval v
  refine ⟨d,hd,fun z => ?_⟩
  rw [he]
  simp [Prod.mk_add_mk]

set_option maxHeartbeats 500000 in
theorem hasFrameVariation_planeParameters :
    HasFrameVariation (framePlaneParameters τ a ha w hw)
      (fun z v => (0,z.2.1 * v.2.1 + w z.2.2 * v.2.2,w z.1 * v.2.1 - τ z.2.1*v.2.2)) := by
  have hb := hasFrameVariation_pivot τ a ha 0
    ((ContinuousLinearMap.fst ℝ A S).comp (ContinuousLinearMap.snd ℝ S (A × S)))
    (w.comp (ContinuousLinearMap.fst ℝ S (A × S))) (fun z => hw z.1)
  have hs := hasFrameVariation_radical τ a ha 0
    (w.comp ((ContinuousLinearMap.snd ℝ A S).comp (ContinuousLinearMap.snd ℝ S (A × S))))
    (fun z => hw z.2.2)
  have hv := hb.mul hs
  refine ⟨hv.one,fun v => ?_⟩
  obtain ⟨d,hd,he⟩ := hv.eval v
  refine ⟨d,hd,fun z => ?_⟩
  rw [he]
  simp [Prod.mk_add_mk]

end Langlands.Global.WeilSiegel
