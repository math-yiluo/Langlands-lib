import Langlands.Global.GeneralLinearResidualDatumLeviContinuation
import Langlands.Global.AdelicWeylParameterEquivalence
import Langlands.Global.Factors.CuspidalPairLineRegularity

/-! # Continuation in independent block determinant coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearStandardFamily AdelicBlockEisensteinGeometry CuspidalPairEisenstein
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Analysis.Meromorphic
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open AdelicBlockScalarSections
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

variable (F : Type) [Field F] [NumberField F]

section Determinant
variable {n : ℕ} (B : Langlands.GeneralLinear.BlockShape n)
local notation "𝕜" => CommRingCat.of F

omit [NumberField F] in
private theorem parabolicBlockCharacter_span
    (χ : rationalCharacters (blockParabolicScheme (Fin n) 𝕜 (blockShapeWeight B))) :
    ∃ m : Fin B.length → ℤ, χ = ∑ j, m j • parabolicBlockCharacter B 𝕜 j := by
  obtain ⟨m, hm⟩ := blockDetCombination_surjective B 𝕜
    (characterRestrict (blockLeviInclusion F B) χ)
  refine ⟨m, (blockLeviInclusion_isRationalLeviSubgroup F B).characterRestrict_bijective.1 ?_⟩
  simpa only [map_sum, map_zsmul, characterRestrict_blockLeviInclusion_parabolicBlockCharacter,
    blockDetCombination_apply] using hm.symm

omit [NumberField F] in
theorem datumBlockParameter_surjective : Function.Surjective (datumBlockParameter F B) := by
  intro lam
  obtain ⟨z, rfl⟩ := (parameterRestrictIsoEquiv (parabolicIso F B)).surjective lam
  suffices ∃ s, determinantParameter F B s = z by
    obtain ⟨s, rfl⟩ := this
    exact ⟨s, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul z χ =>
    obtain ⟨m, rfl⟩ := parabolicBlockCharacter_span F B χ
    refine ⟨fun j => m j • z, ?_⟩
    rw [determinantParameter, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => TensorProduct.smul_tmul _ _ _
  | add x y hx hy =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    exact ⟨s + t, by simp only [determinantParameter, Pi.add_apply,
      TensorProduct.add_tmul, Finset.sum_add_distrib]⟩

omit [NumberField F] in
theorem datumBlockParameter_imaginary (x : Fin B.length → ℝ) :
    datumBlockParameter F B (fun j => (x j : ℂ) * Complex.I) =
      imaginaryParameter F ((family F n).P (blockIndex F n B))
        (∑ j, x j ⊗ₜ[ℤ] blockCharacter F B j) := by
  rw [datumBlockParameter_eq_sum, map_sum]
  rfl

end Determinant

variable (a : ℕ) {b : ℕ} (d : Fin b → ℕ) (hd : ∑ j, (d j + 1) = a + 1)
local notation "B" => cuspidalDatumShape d hd
local notation "P" => StandardParabolicFamily.P (family F (a + 1)) (blockIndex F (a + 1) B)

/-- All block exponents, including the central direction, give linear coordinates
on the complex parameter space of the datum parabolic. -/
def datumBlockEquiv : (Fin b → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P :=
  LinearEquiv.ofBijective
    { toFun := datumBlockParameter F B
      map_add' := by
        intros
        simp only [datumBlockParameter_eq_sum, Pi.add_apply, TensorProduct.add_tmul,
          Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [datumBlockParameter_eq_sum, Pi.smul_apply, RingHom.id_apply,
          Finset.smul_sum, TensorProduct.smul_tmul'] }
    ⟨datumBlockParameter_injective F a d hd, datumBlockParameter_surjective F B⟩

theorem datumBlockEquiv_apply (s : Fin b → ℂ) :
    datumBlockEquiv F a d hd s = datumBlockParameter F B s := rfl

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- A meromorphic coefficient in independent block variables with its unitary
bound and the initial plane values. -/
def HasBlockContinuation (φ : AdelicGL F (a + 1) → ℂ) (i : Fin C.l)
    (g : (Fin b → ℂ) → ℂ) : Prop :=
  (∃ D, (∀ x : Fin b → ℝ, (fun j => (x j : ℂ) * Complex.I) ∈ D) ∧
    IsMeromorphicOn 𝓘(ℂ, Fin b → ℂ) g D) ∧
  (∃ A : ℝ, ∀ x : Fin b → ℝ, ‖g (fun j => (x j : ℂ) * Complex.I)‖ ≤ A) ∧
  ∀ hb : 0 < b, ∃ R : ℝ, ∀ u : DatumCentreSpace d, C.RegularAt R (C.centreEquiv.symm u) → ∀ v,
    g ((datumSingletonChart d hb).planeParameter u v) = C.initialPlaneCoefficient φ u i v

theorem exists_blockContinuation [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)} {φ : AdelicGL F (a + 1) → ℂ}
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) (i : Fin C.l) :
    ∃ g, C.HasBlockContinuation φ i g := by
  obtain ⟨H, h⟩ := C.exists_leviContinuation hS hφ i
  obtain ⟨D, hD, hm⟩ := h.1
  obtain ⟨A, hA⟩ := h.2.1
  let e := datumBlockEquiv F a d hd
  refine ⟨H ∘ e, ⟨e ⁻¹' D, fun x => ?_, hm.2 b e⟩, ⟨A, fun x => ?_⟩,
    h.exists_initialPlane_eq⟩
  · exact hD ⟨_, (datumBlockParameter_imaginary F B x).symm⟩
  · exact le_of_eq_of_le (congrArg (fun z => ‖H z‖) (datumBlockParameter_imaginary F B x)) (hA _)

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
