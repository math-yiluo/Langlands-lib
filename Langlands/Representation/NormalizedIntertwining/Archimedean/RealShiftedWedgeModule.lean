import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentQuotientWedge
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerLowering
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.RealReductive.Vogan.PairModuleFiniteTensor

/-! # Dual exterior pair modules for the real general linear group -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.RealReductive
open scoped TensorProduct Matrix.Norms.Operator Matrix
open private complexScalarMatrix from Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic
open private tangent_skew_and_hasDerivAt_inv from Langlands.Representation.RealReductive.PairCompatibleProof
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "R" => glReal n
local notation "K" => RealReductiveGroup.maximalCompact (R)
local notation "L" => RealReductiveGroup.complexLieAlgebra (R)
local notation "MatR" => Matrix (Fin n) (Fin n) ℝ
local notation "MatC" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => Fin n → ℂ

def standardCompact (n : ℕ) : Representation ℂ (glReal n).maximalCompact (Fin n → ℂ) where
  toFun k := Matrix.toLinAlgEquiv' (complexScalarMatrix ((k.val : Langlands.GeneralLinear n ℝ).val))
  map_one' := by simp
  map_mul' k l := by simp

def standardLie (n : ℕ) : (glReal n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLinAlgEquiv'.toLieEquiv.toLieHom.comp (realOrdinaryLieMatrix n).toLieHom

private def standardVector (x : V) : MatR →ₗ[ℝ] (Fin n → ℂ) where
  toFun A := Matrix.toLinAlgEquiv' (complexScalarMatrix A) x
  map_add' A B := by rw [map_add,map_add,LinearMap.add_apply]
  map_smul' z A := by
    have he : complexScalarMatrix (z • A) = (z : ℂ) • complexScalarMatrix A := by
      ext i j
      simp [complexScalarMatrix]
    rw [he,map_smul,LinearMap.smul_apply,Complex.coe_smul,RingHom.id_apply]

theorem ordinary_adjoint (k : K) (X : L) :
    realOrdinaryLieMatrix n ((R).harishChandraPair.ad k X) =
    complexScalarMatrix k.val.val * realOrdinaryLieMatrix n X * complexScalarMatrix (k.val⁻¹).val := by
  change realOrdinaryLieMatrix n ((R).pairAdjoint k X) = _
  rw [VoganThetaParabolic.pairAdjoint_eq_complexAdjoint]
  induction X using TensorProduct.inductionOn with
  | add X Y hx hy => simp [hx,hy,mul_add,add_mul]
  | tmul z X =>
    rw [(R).complexAdjoint_tmul,realOrdinaryLieMatrix_tmul,realOrdinaryLieMatrix_tmul,
      (R).coe_adjoint_apply,glReal.toUnits_apply]
    change z • (complexScalarMatrix (k.val.val * (X : MatR) * (k.val⁻¹).val)) = _
    rw [map_mul,map_mul,mul_smul_comm,smul_mul_assoc]
    rfl

theorem standard_covariant (k : K) (X : L) :
    standardCompact n k ∘ₗ standardLie n X =
      standardLie n ((R).harishChandraPair.ad k X) ∘ₗ standardCompact n k := by
  change Matrix.toLinAlgEquiv' (complexScalarMatrix k.val.val) *
      Matrix.toLinAlgEquiv' (realOrdinaryLieMatrix n X) =
    Matrix.toLinAlgEquiv' (realOrdinaryLieMatrix n ((R).harishChandraPair.ad k X)) *
      Matrix.toLinAlgEquiv' (complexScalarMatrix k.val.val)
  rw [ordinary_adjoint,← map_mul,← map_mul,mul_assoc (_ * _),← map_mul,
    Units.inv_mul,map_one,mul_one]

theorem standard_tangent (γ : ℝ → K) (X : L) (hγ : (R).IsPairTangent γ X)
    (x : V) (ℓ : Module.Dual ℂ (V)) :
    HasDerivAt (fun t => ℓ (standardCompact n (γ t) x)) (ℓ (standardLie n X x)) 0 := by
  obtain ⟨_,Y,rfl,hY⟩ := hγ
  let f := (ℓ.restrictScalars ℝ).comp (standardVector x)
  change HasDerivAt _ (ℓ (Matrix.toLinAlgEquiv' (realOrdinaryLieMatrix n (1 ⊗ₜ[ℝ] Y)) x)) _
  rw [realOrdinaryLieMatrix_tmul,one_smul]
  exact f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hY

def exteriorCompact (n r : ℕ) : Representation ℂ (glReal n).maximalCompact (Wedge n r) where
  toFun k := exteriorPower.map r (standardCompact n k)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' k l := by
    rw [map_mul]
    exact exteriorPower.map_comp (standardCompact n l) (standardCompact n k)

theorem continuous_exteriorCompact (r : ℕ) (w : Wedge n r) (ℓ : Module.Dual ℂ (Wedge n r)) :
    Continuous fun k => ℓ (exteriorCompact n r k w) := by
  have hw : w ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ r)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x,rfl⟩ := hw
    let b := Pi.basisFun ℂ (Fin n)
    let Φ := (ℓ.compAlternatingMap (exteriorPower.ιMulti ℂ r)).toMultilinearMap
    have he (k : K) : ℓ (exteriorCompact n r k (exteriorPower.ιMulti ℂ r x)) =
        ∑ j : Fin r → Fin n, (∏ i, b.coord (j i) (standardCompact n k (x i))) * Φ (b ∘ j) := by
      change ℓ (exteriorPower.map r (standardCompact n k) (exteriorPower.ιMulti ℂ r x)) = _
      rw [exteriorPower.map_apply_ιMulti]
      change Φ (fun i => standardCompact n k (x i)) = _
      exact (congrArg Φ (funext fun i => (b.sum_repr (standardCompact n k (x i))).symm)).trans (by
        rw [Φ.map_sum]
        simp only [MultilinearMap.map_smul_univ,smul_eq_mul,Function.comp_def,Module.Basis.coord_apply])
    rw [funext he]
    refine continuous_finsetSum _ fun j _ => (continuous_finsetProd _ fun i _ => ?_).mul continuous_const
    exact ((b.coord (j i)).continuous_of_finiteDimensional.comp
      (standardVector (x i)).continuous_of_finiteDimensional).comp
      (Units.continuous_val.comp continuous_subtype_val)
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul a x _ hx => simp only [map_smul,smul_eq_mul]; exact continuous_const.mul hx

/-- Exterior power of the ordinary representation with its differentiated action. -/
abbrev exteriorPair (n r : ℕ) : ModuleRep.{0,0,0} (glReal n).harishChandraPair where
  Space := Wedge n r
  groupAction := exteriorCompact n r
  lieAction := (exteriorPowerLieHom r).comp (standardLie n)
  isGKModule := by
    refine ⟨?_, continuous_exteriorCompact r, ?_, ?_⟩
    · intro w
      unfold FiniteVectors.IsFiniteVector
      infer_instance
    · intro γ X hγ w ℓ
      have h0 : standardCompact n (γ 0) = 1 := by
        rw [(show (glReal n).IsPairTangent γ X from hγ).1,map_one]
      exact hasDerivAt_exteriorPower_map r (fun t => standardCompact n (γ t)) (standardLie n X)
        h0 (standard_tangent γ X hγ) w ℓ
    · intro k X w
      exact LinearMap.congr_fun (exteriorPower_map_comp_derivation r _ _ _ (standard_covariant k X)) w

/-- Scalar Lie action differentiating the absolute determinant twist. -/
def traceCharacter (n : ℕ) (c : ℂ) : (glReal n).complexLieAlgebra →ₗ⁅ℂ⁆ ℂ where
  toFun X := (realOrdinaryLieMatrix n X).trace * c
  map_add' X Y := by rw [map_add,Matrix.trace_add,add_mul]
  map_smul' a X := by rw [map_smul,Matrix.trace_smul,smul_mul_assoc,RingHom.id_apply]
  map_lie' {X Y} := by
    rw [LieEquiv.map_lie,LieRing.of_associative_ring_bracket,Matrix.trace_sub,
      Matrix.trace_mul_comm,sub_self,zero_mul,LieRing.of_associative_ring_bracket,mul_comm,sub_self]

theorem traceCharacter_ad (c : ℂ) (k : K) (X : L) :
    traceCharacter n c ((R).harishChandraPair.ad k X) = traceCharacter n c X := by
  change (realOrdinaryLieMatrix n _).trace * c = (realOrdinaryLieMatrix n X).trace * c
  rw [ordinary_adjoint,Matrix.trace_mul_comm,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

theorem traceCharacter_tangent (c : ℂ) (γ : ℝ → K) (X : L) (hγ : (R).IsPairTangent γ X) :
    traceCharacter n c X = 0 := by
  obtain ⟨h,Y,rfl,hY⟩ := hγ
  have hs := (R).mem_realKAlgebra.mp (tangent_skew_and_hasDerivAt_inv (R) γ Y h hY).1
  rw [glReal.dagger_apply] at hs
  change (realOrdinaryLieMatrix n (1 ⊗ₜ[ℝ] Y)).trace * c = 0
  rw [realOrdinaryLieMatrix_tmul,one_smul,Matrix.trace]
  have hd (i : Fin n) : (Y : MatR) i i = 0 := by
    have hdi := congrFun (congrFun hs i) i
    simp only [Matrix.transpose_apply,Matrix.neg_apply] at hdi
    linarith
  simp [Matrix.diag_apply,hd]

/-- Trace twist leaving the compact action unchanged. -/
abbrev traceTwistPair (F : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (c : ℂ) :
    ModuleRep.{0,0,0} (glReal n).harishChandraPair where
  Space := F.Space
  groupAction := F.groupAction
  lieAction := translationScalarTwist F.lieAction (traceCharacter n c)
  isGKModule := by
    obtain ⟨hfin,hcont,hd,ha⟩ := F.isGKModule
    refine ⟨hfin,hcont,?_,?_⟩
    · intro γ X hγ x ℓ
      change HasDerivAt _ (ℓ ((F.lieAction X + traceCharacter n c X • (1 : Module.End ℂ F.Space)) x)) _
      rw [traceCharacter_tangent c γ X hγ,zero_smul,add_zero]
      exact hd γ X hγ x ℓ
    · intro k X x
      change F.groupAction k ((F.lieAction X + traceCharacter n c X • (1 : Module.End ℂ F.Space)) x) =
        (F.lieAction ((R).harishChandraPair.ad k X) +
          traceCharacter n c ((R).harishChandraPair.ad k X) • (1 : Module.End ℂ F.Space)) (F.groupAction k x)
      rw [traceCharacter_ad]
      simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,map_smul,ha]

/-- The contragredient exterior power twisted by a multiple of the trace. -/
abbrev shiftedWedgePair (n r : ℕ) (c : ℂ) :=
  traceTwistPair ((exteriorPair n r).finiteDual (fun _ _ h => (glReal n).isPairTangent_inv h)) c

theorem standardLie_unit (i j : Fin n) :
    realUnits (standardLie n) i j = unit n i j := by
  change Matrix.toLinAlgEquiv' (realOrdinaryLieMatrix n
    ((realOrdinaryLieMatrix n).symm (Matrix.single i j 1))) = _
  rw [LieEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change Matrix.single i j (1 : ℂ) *ᵥ x = x j • Pi.single i 1
  rw [Matrix.single_mulVec_eq,one_mul]

theorem traceCharacter_unit (i j : Fin n) (c : ℂ) :
    traceCharacter n c ((realOrdinaryLieMatrix n).symm (Matrix.single i j 1)) =
      if i = j then c else 0 := by
  change (realOrdinaryLieMatrix n ((realOrdinaryLieMatrix n).symm (Matrix.single i j 1))).trace * c = _
  rw [LieEquiv.apply_symm_apply]
  by_cases h : i = j <;> simp [h]

theorem shiftedWedgePair_unit (r : ℕ) (c : ℂ) (i j : Fin n) :
    realUnits (shiftedWedgePair n r c).lieAction i j = shiftedWedge n r c i j := by
  change -(exteriorPowerDerivation r (realUnits (standardLie n) i j)).dualMap +
    traceCharacter n c ((realOrdinaryLieMatrix n).symm (Matrix.single i j 1)) •
      (1 : Module.End ℂ (Module.Dual ℂ (Wedge n r))) = _
  rw [standardLie_unit,traceCharacter_unit,shiftedWedge,traceShift]
  split
  · rfl
  · rw [zero_smul]
    rfl

/-- The shifted dual exterior action is realized by a finite pair module. -/
def RealShiftedWedgeModule : Prop :=
  ∀ (n r : ℕ) (c : ℂ), FiniteDimensional ℂ (shiftedWedgePair n r c).Space ∧
    IsShiftedWedge (shiftedWedgePair n r c) r c

theorem realShiftedWedgeModule : RealShiftedWedgeModule := by
  intro n r c
  refine ⟨inferInstance,LinearEquiv.refl ℂ (Module.Dual ℂ (Wedge n r)),?_⟩
  intro i j x
  rw [shiftedWedgePair_unit]
  rfl

#check RealShiftedWedgeModule
end Langlands.NormalizedIntertwining.Archimedean.HighestStep
