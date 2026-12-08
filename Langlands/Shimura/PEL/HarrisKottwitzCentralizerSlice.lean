import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.SimilitudeCentralizerPoints
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement

/-! # The real slice of a rational similitude centralizer -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.Shimura.KottwitzReal Langlands.TraceFormula

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

private theorem mem_centralizer_normalized_iff (y : σ.Points ℝ) (x : normOne σ) :
    x ∈ twistedCentralizer (MonoidHom.id (normOne σ)) (normalized σ y) ↔
      x.val ∈ twistedCentralizer (MonoidHom.id (σ.Points ℝ)) y := by
  rw [twistedCentralizer_id, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  let z := scalarPoint σ (scale σ y)
  have hz : Commute x.val z :=
    ((σ.baseChange ℝ).scalarSimilitude_commute (scale σ y) x.val).symm
  change (x * normalized σ y = normalized σ y * x) ↔ Commute x.val y
  have hnorm : (normalized σ y).val = z⁻¹ * y := rfl
  constructor
  · intro h
    have h' : Commute x.val (normalized σ y).val := congrArg Subtype.val h
    have hprod : Commute x.val (z * (normalized σ y).val) := hz.mul_right h'
    rwa [hnorm, ← mul_assoc, mul_inv_cancel, one_mul] at hprod
  · intro h
    apply Subtype.ext
    change Commute x.val (normalized σ y).val
    rw [hnorm]
    exact hz.inv_right.mul_right h

variable (γ : σ.similitudes)

local notation "τ" => σ.similitudeCentralizerInvolution γ
local notation "y" => σ.diagonalPoints ℝ γ
local notation "S" => twistedCentralizer (MonoidHom.id (σ.Points ℝ)) y
local notation "T" => twistedCentralizer (MonoidHom.id (normOne σ)) (normalized σ y)

/-- The real slice of the centralizer algebra's similitude group identifies
with the centralizer on the ambient real slice. -/
def centralizerSliceEquiv : (τ).realSlice ≃ₜ* T := by
  let e := σ.similitudeCentralizerPointsContinuousEquiv γ ℝ
  have hmul (x : (τ).Points ℝ) :
      multiplier σ (e x).val = multiplier (τ) x :=
    σ.similitudeCentralizerPointsEquiv_multiplier γ ℝ x
  have h₁ (x : (τ).realSlice) : (e x.val).val ∈ normOne σ := by
    change multiplier σ (e x.val).val ^ 2 = 1
    rw [hmul]
    exact x.property
  have h₂ (x : T) : x.val.val ∈ S := (mem_centralizer_normalized_iff σ y x.val).mp x.property
  have h₃ (x : T) : e.symm ⟨x.val.val, h₂ x⟩ ∈ (τ).realSlice := by
    change multiplier (τ) (e.symm ⟨x.val.val, h₂ x⟩) ^ 2 = 1
    rw [← hmul, e.apply_symm_apply]
    exact x.val.property
  refine
    { toFun := fun x => ⟨⟨(e x.val).val, h₁ x⟩,
        (mem_centralizer_normalized_iff σ y ⟨(e x.val).val, h₁ x⟩).mpr (e x.val).property⟩
      invFun := fun x => ⟨e.symm ⟨x.val.val, h₂ x⟩, h₃ x⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val)
        (e.apply_symm_apply ⟨x.val.val, h₂ x⟩)))
      map_mul' := fun x z => Subtype.ext (Subtype.ext
        (congrArg (fun w : S => w.val) (e.map_mul x.val z.val)))
      continuous_toFun := (continuous_subtype_val.comp
        (e.continuous.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _
      continuous_invFun := (e.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }

@[simp]
theorem centralizerSliceEquiv_point (x : (τ).realSlice) :
    (centralizerSliceEquiv σ γ x).val.val =
      (σ.similitudeCentralizerPointsEquiv γ ℝ x.val).val := rfl

end Langlands.Shimura.KottwitzGlobal
