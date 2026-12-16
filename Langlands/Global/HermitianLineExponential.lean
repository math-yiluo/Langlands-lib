import Langlands.Global.HermitianBallOrbits
import Langlands.Global.SimilitudeRealSliceLie
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Real line exponential coordinates for a symmetric coefficient -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.LinearLieGroup NormedSpace Filter
open scoped TensorProduct _root_.Topology

namespace Langlands.Global.WeilSiegel
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ _
variable (a : rationalLevels σ) (ρ : AlgebraInvolution ℚ B)
local notation "τ" => σ.baseChange ℝ
local notation "η" => ρ.baseChange ℝ
local notation "b" => realLevel σ a
local notation "L" => frameLineGroup τ b

/-- The involution adjoint to the line form, tested on the real algebra. -/
def IsFrameLineTwist : Prop := ∀ x : A, τ x * b = b * η x

omit [Module.Finite ℚ B] in
theorem isFrameLineTwist_of_one (ha : (a : B) = 1) : IsFrameLineTwist σ a σ := by
  intro x
  have he : b = 1 := by unfold realLevel; rw [ha]; rfl
  rw [he,mul_one,one_mul]

omit [Module.Finite ℚ B] in
theorem isFrameLineTwist_hermitianTwist (u : Bˣ) (hu : σ (u : B) = u) (ha : (a : B) = u) :
    IsFrameLineTwist σ a (σ.hermitianTwist u hu) := by
  intro x
  unfold realLevel
  rw [ha]
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    simp only [AlgebraInvolution.baseChange_tmul,AlgebraInvolution.hermitianTwist_apply,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,← mul_assoc,Units.mul_inv]
  | add x y hx hy =>
    rw [AlgebraInvolution.apply_add,AlgebraInvolution.apply_add,add_mul,mul_add,hx,hy]

variable {σ a ρ} (ht : IsFrameLineTwist σ a ρ) (h : IsUnit (realLevel σ a))

namespace IsFrameLineTwist

include ht h in
omit [Module.Finite ℚ B] in
theorem mem_skew (x : A) : x ∈ ρ.realSkew ↔ b * x ∈ σ.realSkew := by
  change η x = -x ↔ τ (b * x) = -(b * x)
  rw [AlgebraInvolution.apply_mul,realLevel_symmetric,ht,← mul_neg]
  exact ⟨congrArg (b * ·),fun he => h.mul_left_cancel he⟩

include ht in
/-- Left multiplication by the inverse coefficient carries skew coordinates to
the Lie algebra of the line. -/
def skewEquiv : σ.realSkew ≃ₗ[ℝ] ρ.realSkew where
  toFun z := ⟨(↑h.unit⁻¹ : A) * z.val, (ht.mem_skew h _).mpr (by
    rw [← mul_assoc,show b * (↑h.unit⁻¹ : A) = 1 from h.unit.mul_inv,one_mul]
    exact z.property)⟩
  invFun z := ⟨b * z.val,(ht.mem_skew h _).mp z.property⟩
  left_inv z := Subtype.ext (by
    change b * ((↑h.unit⁻¹ : A) * z.val) = z.val
    rw [← mul_assoc,show b * (↑h.unit⁻¹ : A) = 1 from h.unit.mul_inv,one_mul])
  right_inv z := Subtype.ext (by
    change (↑h.unit⁻¹ : A) * (b * z.val) = z.val
    rw [← mul_assoc,show (↑h.unit⁻¹ : A) * b = 1 from h.unit.inv_mul,one_mul])
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r z := Subtype.ext (mul_smul_comm _ _ _)

variable [Nontrivial B]

include ht h in
/-- The line has exponential Lie algebra the skew subspace for the adjoint involution. -/
theorem lie : IsExpLieAlgebra L ρ.realSkew := by
  obtain ⟨U,ho,h₀,hs,hu⟩ := ρ.isExpLieAlgebra_realSliceUnits.exists_nhds
  refine ⟨?_,U,ho,h₀,hs,?_⟩
  · intro x hx
    change η x = -x at hx
    change τ (exp x) * b * exp x = b
    rw [ht,Langlands.RealReductive.involution_apply_exp,hx,mul_assoc,
      show exp (-x) * exp x = 1 from (expUnit A x).inv_val,mul_one]
  · intro x hx hg
    apply hu x hx
    apply (ρ.mem_realSliceUnits_iff _).mpr
    left
    change τ (exp x) * b * exp x = b at hg
    rw [ht,mul_assoc] at hg
    have he : η (exp x) * exp x = 1 := h.mul_left_cancel (hg.trans (mul_one _).symm)
    change exp x * η (exp x) = 1
    apply (expUnit A x).isUnit.mul_right_cancel
    change exp x * η (exp x) * exp x = 1 * exp x
    rw [mul_assoc,he,mul_one,one_mul]

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (e : S ≃ₗ[ℝ] σ.realSkew)

/-- Exponentiate the skew coordinate after changing to the line form. -/
def lineExp (z : S) : L := (ht.lie h).expG (ht.skewEquiv h (e z))

theorem lineExp_variation :
    IsFrameLineVariation τ b (ht.lineExp h e) (frameBallLine σ a e h) := by
  refine ⟨by simp [lineExp],?_⟩
  let J := frameBallLine σ a e h
  have hd : HasStrictFDerivAt exp (1 : A →L[ℝ] A) (J 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  exact hd.comp (0 : S) J.hasStrictFDerivAt

theorem lineExp_nhds : map (ht.lineExp h e) (𝓝 0) = 𝓝 1 := by
  let H := ht.lie h
  let T := e.trans (ht.skewEquiv h)
  have he : map T (𝓝 0) = 𝓝 0 := by
    have hT : map T (𝓝 0) = 𝓝 (T 0) := T.toContinuousLinearEquiv.toHomeomorph.map_nhds_eq 0
    rwa [map_zero] at hT
  change map (H.expG ∘ T) (𝓝 0) = 𝓝 1
  rw [← map_map,he]
  have h₀ : (0 : ρ.realSkew) ∈ (H.chart 1).symm.source := H.zero_mem_nhd
  have hq : ((H.chart 1).symm : ρ.realSkew → L) = H.expG :=
    funext fun z => one_mul (H.expG z)
  have hr := (H.chart 1).symm.map_nhds_eq h₀
  rw [hq,H.expG_zero] at hr
  exact hr

end IsFrameLineTwist
end Langlands.Global.WeilSiegel
