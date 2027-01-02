import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanLogShell
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitDegreeMeasure

/-! # Ratio and scalar coordinates on the split torus -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.TraceFormula Langlands.Global.AdelicBlockDeterminantCharacter
  Langlands.Global.NormOneIdeleClass
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open scoped Classical _root_.Matrix NNReal

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "v" => IdeleAbsoluteValue.full F
local notation "I" => normOneIdeles F
local notation "Γ" => normOnePrincipal F
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "D" => diagonalIdeles F
local notation "s" => jordanSection F
local notation "C" => AdelicGL.scalar F 2

private theorem scalar_diag (u : Ideles F) : C u = δ (fun _ => u) := by
  apply Units.ext
  rfl

/-- The Jordan section of the second-to-first ratio, times the norm-one scalar. -/
def splitRatioMap : Ideles F × (↥I) →* (↥Z) :=
  MonoidHom.mk' (fun p => ⟨⟨(s p.1).val.val * C p.2.val, by
    change determinantNorm F 2 _ = 1
    rw [map_mul,show determinantNorm F 2 (s p.1).val.val = 1 from (s p.1).val.property,
      determinantNorm_scalar,show v p.2.val = 1 from p.2.property,one_pow,one_mul]⟩,
    ⟨jordanDiagonal F p.1 * fun _ => p.2.val,by rw [map_mul]; rfl⟩⟩)
    fun p q => by
      apply Subtype.ext
      apply Subtype.ext
      change (s (p.1 * q.1)).val.val * C (p.2.val * q.2.val) =
        ((s p.1).val.val * C p.2.val) * ((s q.1).val.val * C q.2.val)
      rw [map_mul,map_mul,Subgroup.coe_mul,Subgroup.coe_mul]
      change δ (jordanDiagonal F p.1) * δ (jordanDiagonal F q.1) * _ =
        (δ (jordanDiagonal F p.1) * _) * (δ (jordanDiagonal F q.1) * _)
      rw [scalar_diag,scalar_diag,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul,
        mul_mul_mul_comm]
local notation "q₀" => splitRatioMap F

theorem continuous_splitRatioMap : Continuous (q₀) :=
  ((continuous_subtype_val.comp (continuous_subtype_val.comp
    ((continuous_jordanSection F).comp continuous_fst))).mul
      ((C).continuous.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _ |>.subtype_mk _

theorem diagonalIdeles_splitRatioMap (p : Ideles F × (↥I)) :
    D (q₀ p) = jordanDiagonal F p.1 * fun _ => p.2.val := by
  apply diagonalIdeles_eq
  change (s p.1).val.val * C p.2.val = _
  rw [scalar_diag,map_mul]; rfl

theorem diagonalDegree_splitRatioMap (p : Ideles F × (↥I)) :
    diagonalDegree F (q₀ p) = -(splitLog F p.1) / 2 := by
  simp only [diagonalDegree,diagonalIdeles_splitRatioMap,Pi.mul_apply,jordanDiagonal,
    Matrix.cons_val_zero,splitLog_mul,splitLog_splitIdele,splitLog_normOne,add_zero]

/-- The inverse records the ratio and removes the degree from the first entry. -/
def splitRatioInv (x : Z) : Ideles F × (↥I) :=
  (D x 1 / D x 0, ((jordanLogChart F).symm (D x 0)).2)

theorem continuous_splitRatioInv : Continuous (splitRatioInv F) := by
  have h (i : Fin 2) := (continuous_apply i).comp (continuous_diagonalIdeles F)
  exact ((h 1).div' (h 0)).prodMk (continuous_snd.comp ((jordanLogChart F).symm.continuous.comp (h 0)))

private theorem splitRatio_left : Function.LeftInverse (splitRatioInv F) (q₀) := by
  intro p
  apply Prod.ext
  · simp only [splitRatioInv,diagonalIdeles_splitRatioMap,Pi.mul_apply,jordanDiagonal,
      Matrix.cons_val_one,Matrix.cons_val_zero]
    rw [mul_div_mul_right_eq_div,mul_div_cancel_left]
  · change ((jordanLogChart F).symm (D (q₀ p) 0)).2 = p.2
    rw [diagonalIdeles_splitRatioMap]
    change ((jordanLogChart F).symm (jordanLogChart F (Multiplicative.ofAdd
      (-(splitLog F p.1) / 2),p.2))).2 = _
    rw [ContinuousMulEquiv.symm_apply_apply]

private theorem splitRatio_right : Function.RightInverse (splitRatioInv F) (q₀) := by
  intro x
  have hd : determinantNorm F 2 x.val.val = 1 := x.val.property
  rw [← diagonalIdeles_val F x,determinantNorm_idele_diagonal,← map_mul] at hd
  have hsum : splitLog F (D x 0) + splitLog F (D x 1) = 0 := by
    rw [← splitLog_mul,splitLog,hd,Units.val_one,NNReal.coe_one,Real.log_one]
  have ht : -(splitLog F (D x 1 / D x 0)) / 2 = splitLog F (D x 0) := by
    have h := splitLog_mul F (D x 1 / D x 0) (D x 0)
    rw [div_mul_cancel] at h
    linarith
  have h0 : splitIdele F (splitLog F (D x 0)) * ((jordanLogChart F).symm (D x 0)).2.val = D x 0 :=
    (jordanLogChart F).apply_symm_apply _
  apply diagonalIdeles_injective F
  rw [diagonalIdeles_splitRatioMap]
  funext i
  fin_cases i <;> simp only [Pi.mul_apply,splitRatioInv,jordanDiagonal,ht]
  · exact h0
  · change splitIdele F (splitLog F (D x 0)) * (D x 1 / D x 0) *
      ((jordanLogChart F).symm (D x 0)).2.val = D x 1
    rw [mul_right_comm,h0,mul_div_cancel]

/-- Ratio coordinates as an isomorphism of topological groups. -/
def splitRatioChart : Ideles F × (↥I) ≃ₜ* (↥Z) where
  toFun := q₀
  invFun := splitRatioInv F
  left_inv := splitRatio_left F
  right_inv := splitRatio_right F
  map_mul' := (q₀).map_mul
  continuous_toFun := continuous_splitRatioMap F
  continuous_invFun := continuous_splitRatioInv F

theorem splitRatioMap_principal (a b : Fˣ) :
    q₀ (diagonalUnits F a,(jordanPrincipalEquiv F b).val) = rationalDiagonal F ![b,a*b] := by
  have ha : splitLog F (diagonalUnits F a) = 0 := splitLog_normOne F (jordanPrincipalEquiv F a).val
  have h0 : splitIdele F 0 = 1 := by
    have he := splitIdele_add F 0 0
    rw [add_zero] at he
    exact (mul_left_cancel (show splitIdele F 0 * splitIdele F 0 = splitIdele F 0 * 1 by
      rw [mul_one,← he]))
  apply diagonalIdeles_injective F
  rw [diagonalIdeles_splitRatioMap,diagonalIdeles_rational]
  funext i
  fin_cases i <;> simp only [Pi.mul_apply,jordanDiagonal,ha,neg_zero,zero_div,h0,one_mul]
  · exact one_mul _
  · exact (map_mul (diagonalUnits F) a b).symm

/-- The two independent principal norm-one idèles give precisely the rational diagonal. -/
def splitRatioPrincipal : (↥Γ) × (↥Γ) ≃ (↥Λ) :=
  Equiv.ofBijective (fun p => ⟨q₀ (p.1.val.val,p.2.val),by
    obtain ⟨a,ha⟩ := (jordanPrincipalEquiv F).surjective p.1
    obtain ⟨b,hb⟩ := (jordanPrincipalEquiv F).surjective p.2
    rw [← ha,← hb]
    change q₀ (diagonalUnits F a,_) ∈ Λ
    rw [splitRatioMap_principal]
    exact rationalDiagonal_mem F _⟩) (by
      constructor
      · intro p q h
        have he := (splitRatio_left F).injective (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst he))) (Subtype.ext (congrArg Prod.snd he))
      · intro x
        obtain ⟨t,ht⟩ := (mem_rationalDiagonal_iff F x.val).mp x.property
        refine ⟨(jordanPrincipalEquiv F (t 1 / t 0),jordanPrincipalEquiv F (t 0)),Subtype.ext ?_⟩
        change q₀ (diagonalUnits F (t 1 / t 0),_) = x.val
        rw [splitRatioMap_principal,div_mul_cancel,← ht]
        exact congrArg (rationalDiagonal F) (by funext i; fin_cases i <;> rfl))

end Langlands.KazhdanPatterson.RankTwoMoments
