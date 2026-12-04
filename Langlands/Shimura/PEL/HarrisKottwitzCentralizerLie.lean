import Langlands.Shimura.PEL.HarrisKottwitzMatrixRealization
import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The matrix Lie algebras of the Harris real centralizers -/

noncomputable section

open NumberField Algebra NormedSpace
open Langlands.LinearLieGroup Langlands.TraceFormula
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "s" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished

theorem pointMatrices_mul (g k : G) :
    pointMatrices D C (g * k) = pointMatrices D C g * pointMatrices D C k :=
  (D.realMatrixEquiv C).map_mul _ _

theorem pointMatrices_similitude (g : G) :
    pointMatrices D C g * s (pointMatrices D C g) = algebraMap ℝ M (multiplier σ g : ℝ) := by
  have hg := ((AlgebraInvolution.baseChange σ ℝ).mem_similitudes_iff g.val).mp g.property
  change g.realElement * (AlgebraInvolution.baseChange σ ℝ) g.realElement = algebraMap ℝ B (multiplier σ g : ℝ) at hg
  change D.realMatrixEquiv C g.realElement * s (D.realMatrixEquiv C g.realElement) = _
  rw [← D.realMatrixEquiv_involution, ← map_mul, hg, AlgEquiv.commutes]

theorem pointMatrices_injective : Function.Injective (pointMatrices D C) := by
  intro g k h
  have hν : algebraMap ℝ M (multiplier σ g : ℝ) =
      algebraMap ℝ M (multiplier σ k : ℝ) := by
    rw [← pointMatrices_similitude D C g, h, pointMatrices_similitude]
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  have hentry := congrArg (fun m : M => m C.distinguished i i) hν
  apply Subtype.ext
  apply Prod.ext
  · exact Units.ext ((D.realMatrixEquiv C).injective h)
  · apply Units.ext
    have h' : (multiplier σ g : ℝ) = (multiplier σ k : ℝ) := by
      simpa [Matrix.algebraMap_matrix_apply] using hentry
    exact h'

theorem commute_pointMatrices_iff {g k : G} :
    Commute (pointMatrices D C g) (pointMatrices D C k) ↔ Commute g k := by
  constructor
  · intro hm
    change g * k = k * g
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      apply (D.realMatrixEquiv C).injective
      change pointMatrices D C (g * k) = pointMatrices D C (k * g)
      simp only [pointMatrices_mul, hm.eq]
    · exact mul_comm _ _
  · intro h
    have h' : pointMatrices D C g * pointMatrices D C k =
        pointMatrices D C k * pointMatrices D C g := by
      simpa only [pointMatrices_mul] using congrArg (pointMatrices D C) h.eq
    exact h'

/-- The centralizer on the quotient section is given by commutation with
the original real point. -/
theorem mem_sliceCentralizer_iff_commute {γ : G} {g : G₁} :
    g ∈ sliceCentralizer D γ ↔ Commute g.val γ := by
  have hp := scalarPoint_mul_normalized σ γ
  have hc : Commute g.val (scalarPoint σ (scale σ γ)) :=
    Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ γ)).property _
  have hnorm : g ∈ sliceCentralizer D γ ↔ Commute g.val (normalized σ γ).val := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply]
    constructor
    · intro hg
      have he := congrArg Subtype.val hg
      change g.val⁻¹ * (normalized σ γ).val * g.val = (normalized σ γ).val at he
      change g.val * (normalized σ γ).val = (normalized σ γ).val * g.val
      calc
        _ = g.val * (g.val⁻¹ * (normalized σ γ).val * g.val) :=
          congrArg (g.val * ·) he.symm
        _ = _ := by simp only [← mul_assoc, mul_inv_cancel, one_mul]
    · intro hg
      apply Subtype.ext
      change g.val⁻¹ * (normalized σ γ).val * g.val = (normalized σ γ).val
      rw [mul_assoc, ← hg.eq, inv_mul_cancel_left]
  rw [hnorm]
  constructor
  · intro hm
    exact hp ▸ hc.mul_right hm
  · intro hγ
    change Commute g.val ((scalarPoint σ (scale σ γ))⁻¹ * γ)
    exact hc.inv_right.mul_right hγ

local notation "J" γ:max => normOneSubgroupMatrixUnit D C (sliceCentralizer D γ)

/-- The matrix image of a slice centralizer is cut out by the normalized
multiplier, similitude, and commutation equations. -/
theorem mem_sliceCentralizerMatrixRange_iff (γ : G) (U : (M × ℝ)ˣ) :
    U ∈ (J γ).range ↔
      let u := (U.val : M × ℝ).1
      let ν := (U.val : M × ℝ).2
      ν ^ 2 = 1 ∧ u * s u = algebraMap ℝ M ν ∧
        Commute u (pointMatrices D C γ) := by
  constructor
  · rintro ⟨g, rfl⟩
    change ((multiplier σ g.val.val : ℝ)) ^ 2 = 1 ∧
      pointMatrices D C g.val.val * s (pointMatrices D C g.val.val) =
        algebraMap ℝ M (multiplier σ g.val.val : ℝ) ∧ _
    have hν : (multiplier σ g.val.val) ^ 2 = 1 := g.val.property
    refine ⟨?_, pointMatrices_similitude D C g.val.val, ?_⟩
    · simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun r : ℝˣ => (r : ℝ)) hν
    · exact (commute_pointMatrices_iff D C).mpr
        ((mem_sliceCentralizer_iff_commute D).mp g.property)
  · rintro ⟨hν, hU, hcomm⟩
    let e := D.realMatrixEquiv C
    let p : Mˣ × ℝˣ := MulEquiv.prodUnits U
    let a : Bˣ := Units.map e.symm.toMonoidHom p.1
    have ha : e (a : B) = (p.1 : M) := e.apply_symm_apply _
    let g : G := ⟨(a, p.2), by
      apply ((AlgebraInvolution.baseChange σ ℝ).mem_similitudes_iff _).mpr
      change (a : B) * (AlgebraInvolution.baseChange σ ℝ) (a : B) = algebraMap ℝ B (p.2 : ℝ)
      apply e.injective
      change e ((a : B) * (AlgebraInvolution.baseChange σ ℝ) (a : B)) = e (algebraMap ℝ B (p.2 : ℝ))
      rw [map_mul, D.realMatrixEquiv_involution C, ha, AlgEquiv.commutes]
      exact hU⟩
    let g₁ : G₁ := ⟨g, by
      change p.2 ^ 2 = 1
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hν)⟩
    have hg : g₁ ∈ sliceCentralizer D γ := by
      apply (mem_sliceCentralizer_iff_commute D).mpr
      apply (commute_pointMatrices_iff D C).mp
      change Commute (e (a : B)) (pointMatrices D C γ)
      rw [ha]
      exact hcomm
    refine ⟨⟨g₁, hg⟩, ?_⟩
    apply Units.ext
    exact Prod.ext ha rfl

/-- The Lie algebra of the closed matrix image of a real slice centralizer. -/
abbrev sliceCentralizerMatrixLie (γ : G) : Submodule ℝ (M × ℝ) :=
  lieSubmodule (J γ).range
    (isClosedEmbedding_normOneSubgroupMatrixUnit D C _ (isClosed_sliceCentralizer D γ)).isClosed_range

/-- The real slice centralizer Lie algebra consists of the skew-adjoint
commutant, with zero infinitesimal multiplier. -/
theorem mem_sliceCentralizerMatrixLie_iff (γ : G) (X : M × ℝ) :
    X ∈ sliceCentralizerMatrixLie D C γ ↔
      X.2 = 0 ∧ s X.1 = -X.1 ∧ Commute X.1 (pointMatrices D C γ) := by
  let τ := harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
  refine (mem_lieSubmodule _).trans ?_
  constructor
  · intro hX
    have himg (t : ℝ) :
        (Real.exp (t * X.2)) ^ 2 = 1 ∧
        exp (t • X.1) * s (exp (t • X.1)) = algebraMap ℝ M (Real.exp (t * X.2)) ∧
        Commute (exp (t • X.1)) (pointMatrices D C γ) := by
      have h := (mem_sliceCentralizerMatrixRange_iff D C γ _).mp (hX t)
      simp only [coe_expUnit, Prod.fst_exp, Prod.snd_exp, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, ← Real.exp_eq_exp_ℝ] at h
      exact h
    have hsquare : (Real.exp X.2) ^ 2 = 1 := by simpa only [one_mul] using (himg 1).1
    have h0 : X.2 = 0 := (Real.exp_eq_one_iff X.2).mp
      ((sq_eq_one_iff.mp hsquare).resolve_right (by linarith [Real.exp_pos X.2]))
    have he (t : ℝ) : exp (t • X.1) * s (exp (t • X.1)) = 1 := by
      have h := (himg t).2.1
      rw [h0, mul_zero, Real.exp_zero, map_one] at h
      exact h
    have hd : HasDerivAt (fun t : ℝ => exp (t • X.1)) X.1 0 := by
      have h := hasDerivAt_exp_smul_const X.1 (0 : ℝ)
      simp only [zero_smul, exp_zero, one_mul] at h
      exact h
    have hs : HasDerivAt (fun t : ℝ => s (exp (t • X.1))) (s X.1) 0 := by
      have h := τ.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
      exact h
    have hde : HasDerivAt (fun t : ℝ => exp (t • X.1) * s (exp (t • X.1)))
        (X.1 + s X.1) 0 := by
      have h := hd.mul hs
      simp only [zero_smul, exp_zero, AlgebraInvolution.apply_one, mul_one, one_mul] at h
      exact h
    rw [funext he] at hde
    have hskew : s X.1 = -X.1 := by
      have hsum : X.1 + s X.1 = 0 := hde.unique (hasDerivAt_const _ _)
      exact eq_neg_of_add_eq_zero_right hsum
    have hdL := hd.mul_const (pointMatrices D C γ)
    have hdR := hd.const_mul (pointMatrices D C γ)
    have hcomm (t : ℝ) := (himg t).2.2.eq
    rw [funext hcomm] at hdL
    refine ⟨h0, hskew, ?_⟩
    change X.1 * pointMatrices D C γ = pointMatrices D C γ * X.1
    exact hdL.unique hdR
  · rintro ⟨h0, hskew, hc⟩ t
    apply (mem_sliceCentralizerMatrixRange_iff D C γ _).mpr
    simp only [coe_expUnit, Prod.fst_exp, Prod.snd_exp, Prod.smul_fst, Prod.smul_snd, h0,
      smul_zero, exp_zero, one_pow, map_one, true_and]
    refine ⟨?_, (hc.smul_left t).exp_left⟩
    rw [AlgebraInvolution.apply_exp, AlgebraInvolution.apply_smul, hskew, smul_neg,
      ← exp_add_of_commute (Commute.refl (t • X.1)).neg_right, add_neg_cancel, exp_zero]

end Langlands.Shimura.KottwitzReal
