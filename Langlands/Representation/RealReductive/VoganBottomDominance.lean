import Langlands.Representation.RealReductive.VoganModelFlag
import Langlands.Representation.RealReductive.CompactCartanRootReflection
import Langlands.Representation.RealReductive.CompactCartanCorootPeriod
import Langlands.Representation.RealReductive.CompactCartanLowestKTypeDominance

/-! # Dominance away from the Levi roots -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup VoganThetaParabolic
open scoped TensorProduct
open private RealReductiveGroup.rootPairing_self_pos from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {T : LieSubalgebra ℝ R.compactModel.lieAlgebra} {D : T}
  {Δ : Set (T →ₗ[ℝ] ℂ)} {α lam : T →ₗ[ℝ] ℂ}
local notation "C" => R.compactModel
local notation "p" => fun Y : T => R.compactTmul (-Complex.I) (R.compactModelReal Y)
local notation "X" => R.compactModel.rootReflection T α D
namespace RealReductiveGroup

theorem model_reflect (ht : (C).IsCompactCartan T) (ha : (C).IsCompactRoot T α) :
    ∃ k : R.maximalCompact, ∀ Y : T, R.compactPair.ad k ((p) Y) = (p) ((C).rootReflection T α Y) := by
  have hi : (C).IsImaginaryCartanRoot T α :=
    ⟨ha.1,(compactCartanRootNegation (C) T ht α ha.1).1⟩
  obtain ⟨U,V,hu,_⟩ := (C).exists_isCompactCartanRootPlane ht.1 hi ha
  let k := (C).compactCartanRootReflectionRepresentative α U
  refine ⟨k.val,fun Y => ?_⟩
  have had : R.adjoint (k.val : G) (R.compactModelReal Y).val =
      (R.compactModelReal ((C).rootReflection T α Y)).val := by
    apply Subtype.ext
    rw [coe_adjoint_apply,compactModelReal_val,compactModelReal_val]
    exact congrArg Subtype.val ((C).adjoint_compactCartanRootReflectionRepresentative ht.1 hi hu Y)
  apply Subtype.ext
  change (-Complex.I) ⊗ₜ[ℝ] R.adjoint (k.val : G) (R.compactModelReal Y).val =
    (-Complex.I) ⊗ₜ[ℝ] (R.compactModelReal ((C).rootReflection T α Y)).val
  rw [had]

theorem model_reflect_ne (ht : (C).IsCompactCartan T) (ha : (C).IsRoot T α)
    (hp : 0 < (α D).im) : (p) (X) ≠ (p) D := by
  intro h
  have he : (-Complex.I) ⊗ₜ[ℝ] (R.compactModelReal (X)).val =
      (-Complex.I) ⊗ₜ[ℝ] (R.compactModelReal D).val := congrArg Subtype.val h
  have hu : (R.compactModelReal (X)).val = (R.compactModelReal D).val := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he
  have hx : (X) = D := Subtype.ext (R.compactModelReal.injective (Subtype.ext hu))
  have he' := (C).reflect_im α α D
  rw [hx,(C).compactCartanCorootEvaluation_self ht ha] at he'
  linarith

end RealReductiveGroup

variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} {μ : VoganCompactType.{u,v,w} Q.levi.group}
local notation "Z" => γ.compactGradingPoint

/-- A simultaneous weight of the compact Levi type with the transfer determinant twist,
expressed on the Cartan of the connected compact group. -/
def VoganThetaParabolic.IsTransferWeight (Q : VoganThetaParabolic R)
    (μ : VoganCompactType.{u,v,w} Q.levi.group) (lam : T →ₗ[ℝ] ℂ) : Prop :=
  ∃ x : μ.module.Space, x ≠ 0 ∧ ∀ Y : T, ∃ W : Q.levi.group.kAlgebra,
    Q.compactLieInclusion W = (p) Y ∧
    μ.module.lieAction W x = (-Complex.I * lam Y - Q.transferTrace W) • x

namespace VoganCharacterData.IsFineCompactLabel
variable (hm : γ.IsFineCompactLabel Q P δ ν μ) (ht : R.compactModel.IsCompactCartan T)
  (hd : R.compactModel.IsPositiveSystem T Δ) (hD : R.compactModel.InCompactChamber Δ D)
  (hz : R.compactTmul (-Complex.I) (R.compactModelReal D) = γ.compactGradingPoint)
  (hw : Q.IsTransferWeight μ lam)

include hm hz hw in
theorem transfer_grade : (lam D).im = hm.1.1.1.bottomValue.re := by
  obtain ⟨x,hx,h⟩ := hw
  obtain ⟨Y,hY,he⟩ := h D
  have ha := smul_left_injective ℂ hx (he.symm.trans (hm.bottom_scalar Y (hY.trans hz) x))
  simpa using congrArg Complex.re (sub_left_inj.mp ha)

include hm ht hd hD hz hw
set_option maxHeartbeats 800000 in
theorem transfer_simple_strict (ha : IsSimpleRoot ((C).compactPositiveRoots Δ) α)
    (hp : 0 < (α D).im) : -1 < (C).compactCartanCorootEvaluation α lam := by
  have hg := hm.transfer_grade hz hw
  obtain ⟨B⟩ := R.exists_compactModelFlag ht
  obtain ⟨k,hk⟩ := model_reflect ht ha.1.2
  have had : R.compactPair.ad k (Z) = (p) (X) := by rw [← hz]; exact hk D
  have hne : R.compactPair.ad k (Z) ≠ Z := by
    rw [had,← hz]; exact model_reflect_ne ht ha.1.2.1 hp
  obtain ⟨x,hx,h⟩ := hw
  obtain ⟨Y,hY,he⟩ := h (X)
  have hb := hm.bottom_strict_crossing k B.flag (B.point D) (B.point (X))
    ((B.point_val D).trans hz) ((B.point_val _).trans had.symm) hne Y (hY.trans had.symm) x hx _ he
  rw [sub_add_cancel,← hg] at hb
  have hl : (lam (X)).im < (lam D).im + (α D).im := by
    simpa using hb.trans_le (add_le_add_right (B.crossing ht hd hD ha) _)
  rw [(C).reflect_im] at hl
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith

theorem transfer_dominant (hi : (C).IsAnalyticallyIntegral T lam)
    (hl : ∀ β, IsSimpleRoot ((C).compactPositiveRoots Δ) β → (β D).im = 0 →
      0 ≤ (C).rootPairing T lam β) : (C).IsCompactCartanDominantIntegralWeight T Δ lam := by
  have : ConnectedSpace (Subgroup.connectedComponentOfOne R.maximalCompact) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  refine ⟨(C).isDominant_compactPositiveRoots_of_simple ht hd ?_,hi⟩
  intro β hβ
  rcases (hD β hβ.1).eq_or_lt with h|h
  · exact hl β hβ h.symm
  have hx := hm.transfer_simple_strict ht hd hD hz hw hβ h
  obtain ⟨n,hn⟩ := (C).exists_int_compactCartanCorootEvaluation_of_isAnalyticallyIntegral
    (C).isInnerType_of_connectedSpace ht hβ.1.2.1 hi
  rw [hn] at hx
  have hni : -1 < n := by exact_mod_cast hx
  have hn0 : 0 ≤ (C).compactCartanCorootEvaluation β lam := by
    rw [hn]; exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  rw [compactCartanCorootEvaluation_apply] at hn0
  exact nonneg_of_mul_nonneg_right hn0 (div_pos (by norm_num) (RealReductiveGroup.rootPairing_self_pos (C) ht hβ.1.2.1))

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
