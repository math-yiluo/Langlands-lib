import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorLine

/-! # Lowering a real discrete series by one weight -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.Automorphic Langlands.LocalFactor.Archimedean
open Langlands.Classification.SegmentProductCuspidalEmbedding
open HighestStep VoganThetaParabolic
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
open private leftTensor_intertwines untwistLine from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTensorProjection
open private centralProjectionOfQuotient from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentQuotientProjection
open private tensor_scalar from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentInduction
open private evaluate from Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSingletonHead

/-- Increase the positive discrete weight by one with exponent unchanged. -/
def nextData (d : ComplexCharacterData) : ComplexCharacterData :=
  characterOfParams (d.weight + 1) d.exponent

namespace Singleton
local notation "σ" => mergedComplexLeviPairing 1
local notation "hσ" => mergedComplexLeviPairing_involutive 1
local notation "B" => shape (Nat.succ_pos 0)
local notation "F" => shiftedWedgePair 2 1 (1/2)
local notation "L" => RealReductiveGroup.complexLieAlgebra (glReal 2)
variable (d : ComplexCharacterData)
local notation "tr₀" => realFlagTrace B (positiveDiagonal 0 0 d) σ hσ
local notation "tr₁" => realFlagTrace B (positiveDiagonal 0 0 (nextData d)) σ hσ
local notation "tr₂" => realFlagTrace B (positiveDiagonal 0 0 (raisedData d 1)) σ hσ

private theorem lower_trace (Y : L) : tr₁ Y + -halfGap Y = tr₀ Y := by
  rw [evaluate,evaluate,halfGap]
  simp [nextData]
  ring

private theorem higher_trace (Y : L) : tr₁ Y + halfGap Y = tr₂ Y := by
  rw [evaluate,evaluate,halfGap]
  simp [nextData,raisedData]
  ring

private theorem separate (hd : 0 < d.weight) :
    ∃ z : (glReal 2).envelopingCenter, dualExteriorCharacter (discretePair d) z = 1 ∧
      dualExteriorCharacter (discretePair (raisedData d 1)) z = 0 := by
  apply exists_normalizedCentralDifference
  intro h
  have hp := (realPairedNormalizedCharacter_eq_iff (Equiv.refl _) (fun _ => rfl) _ _).mp h
  obtain ⟨i,hi⟩ := (List.mem_ofFn.mp (hp.mem_iff.mpr
    (List.mem_ofFn.mpr ⟨0,rfl⟩ : discretePair (raisedData d 1) 0 ∈ List.ofFn (discretePair (raisedData d 1)))))
  have hpos : (0 : ℝ) < d.weight := by exact_mod_cast hd
  have hr := congrArg Complex.re hi
  fin_cases i <;> simp [discretePair,raisedData] at hr
  linarith

private theorem kernel_scalar {K A : Type} [Group K] [TopologicalSpace K] [LieRing A]
    [LieAlgebra ℂ A] {P : HarishChandraPair K A} (D R T : ModuleRep.{0,0,0} P)
    (l : D.Space ≃ₗ[ℂ] ℂ) (f : R.Space →ₗ[ℂ] T.Space) (Y : A) (a b : ℂ)
    (hD : ∀ x, D.lieAction Y x = a • x) (hR : ∀ y, f y = 0 → R.lieAction Y y = b • y)
    (v : D.Space ⊗[ℂ] R.Space) (hv : f.lTensor D.Space v = 0) :
    tensorLieAction D.lieAction R.lieAction Y v = (a+b) • v := by
  let y := untwistLine D R l v
  have he : v = l.symm 1 ⊗ₜ[ℂ] y := by
    apply (untwistLine D R l).injective
    change y = l (l.symm 1) • y
    rw [LinearEquiv.apply_symm_apply,one_smul]
  have hy : f y = 0 := by
    rw [he,LinearMap.lTensor_tmul] at hv
    have h := congrArg (untwistLine D T l) hv
    rw [map_zero] at h
    change l (l.symm 1) • f y = 0 at h
    rwa [LinearEquiv.apply_symm_apply,one_smul] at h
  rw [he,tensorLieAction_tmul,hD,hR y hy,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,add_smul]

/-- Projecting the raised singleton tensored with the shifted dual to the
original character recovers the original singleton quotient. -/
def RealDualExteriorStep : Prop :=
  ∀ (d : ComplexCharacterData) (δ J δ' X : Block ℝ 2),
    δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
    IsRealUnitaryDiscreteBlock (.induced d) →
    IsSegmentQuotient J δ 0 (by decide) (Nat.mul_two 1) (-((0 : ℕ) : ℝ)/2) →
    δ'.IsIrreducibleAdmissible → IsRealLanglandsParameter δ' [.induced (nextData d)] →
    IsSegmentQuotient X δ' 0 (by decide) (Nat.mul_two 1) (-((0 : ℕ) : ℝ)/2) →
    RealSegmentCentralProjection (dualExteriorCharacter (discretePair d))
      (realBlockPairModule J) (dualExteriorTensor X 1 (1/2))

#check RealDualExteriorStep

theorem realDualExteriorStep : RealDualExteriorStep := by
  intro d δ J δ' X hδ hp hu hJ hδ' hp' hX
  have hd : 0 < d.weight := hu.2
  have hu' : IsRealUnitaryDiscreteBlock (.induced (nextData d)) :=
    ⟨hu.1,show 0 < d.weight + 1 by omega⟩
  obtain ⟨Q,D,hQ,hP,⟨l⟩,_,hD⟩ := positiveFlag 0 0 (nextData d)
  obtain ⟨T,f,hf,hs,⟨t⟩,hT,hk⟩ := realDualExteriorLine Q hQ
  let R := Q.restrictCoefficient (F)
  let W := D.tensorProduct R (fun _ _ h => Q.intermediateTangent_one h)
  let W₀ := D.tensorProduct T (fun _ _ h => Q.intermediateTangent_one h)
  have h₀ (Y : Q.lie) (x : W₀.Space) : W₀.lieAction Y x =
      realFlagTrace B (positiveDiagonal 0 0 d) σ hσ Y.val • x := by
    rw [← lower_trace d]
    exact tensor_scalar D T Y _ _ (hD Y) (hT Y) x
  have hbase := singletonInduction δ J d hδ hp hu hJ Q W₀ hQ hP
    ⟨(TensorProduct.congr l t).trans (TensorProduct.lid ℂ ℂ)⟩ h₀
  have hh := singletonInduction δ' X (nextData d) hδ' hp' hu' hX Q D hQ hP ⟨l⟩ hD
  have hfull := thetaParabolicTensor _ _ (glReal 2) Q Q.degree D (realBlockPairModule X) (F) hh
  obtain ⟨z,hz,he⟩ := separate d hd
  let a := f.lTensor D.Space
  have ha : W.Intertwines W₀ a := leftTensor_intertwines (A := Q.parabolicPair)
    (fun _ _ h => Q.intermediateTangent_one h) D R T f hf
  refine centralProjectionOfQuotient Q W₀ W a ha (LinearMap.lTensor_surjective D.Space hs)
    _ z hz ?_ Q.degree (realBlockPairModule J) _ (fun C ε =>
      realDualExteriorCovariant d Q hQ W₀ C ε h₀) hbase hfull
  intro b hb hzero
  have h := paired_covariant (raisedData d 1) Q hQ b (fun Y u => by
    rw [hb Y u,← higher_trace d]
    exact kernel_scalar D R T l f Y _ _ (hD Y) (hk Y) (b u) (LinearMap.congr_fun hzero u)) z
  rwa [he,zero_smul] at h

end Singleton
end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
