import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor
import Langlands.Shimura.Unitary.HarrisArithmeticQuotient
import Langlands.Shimura.Unitary.HarrisUnitaryPair
import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Topology.Homotopy.Contractible

/-! # The real geometry of the Harris norm-one domain -/

noncomputable section

open NormedSpace Set Topology Langlands.Archimedean
open scoped ComplexOrder Matrix

/-- The matrix exponential is continuous for the entrywise topology. -/
private theorem continuous_matrixExp (n : ℕ) :
    Continuous (exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := by
  open scoped Matrix.Norms.Operator in exact exp_continuous

open scoped Matrix.Norms.L2Operator MatrixOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Shimura

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → B)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "G₁" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "X₁" => HarrisUnitaryDomain n I d

private def harrisUnitaryMatrix (i : I) (g : G₁) : Bˣ where
  val := g.val.val i
  inv := (g.val⁻¹ : Mˣ).val i
  val_inv := congrFun g.val.val_inv i
  inv_val := congrFun g.val.inv_val i

private theorem harrisUnitaryMatrix_condition (i : I) (g : G₁) :
    (harrisUnitaryMatrix i g : B) *
      signatureAdjoint n (if i = d then n - 1 else n) (harrisUnitaryMatrix i g : B) = 1 :=
  congrFun (((σ).mem_unitary_iff g.val).mp g.property) i

private def signatureConjugation (n r : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  Unitary.conjStarAlgAut ℝ _ ⟨signatureMatrix n r, by
    rw [Unitary.mem_iff, signatureMatrix_star, signatureMatrix_sq]
    exact ⟨rfl, rfl⟩⟩

private theorem signatureConjugation_apply (r : ℕ) (a : B) :
    signatureConjugation n r a = signatureMatrix n r * a * signatureMatrix n r := by
  rw [signatureConjugation, Unitary.conjStarAlgAut_apply]
  change _ * _ * star (signatureMatrix n r) = _
  rw [signatureMatrix_star]

private theorem continuous_signatureConjugation (r : ℕ) :
    Continuous (signatureConjugation n r : B → B) := by
  change Continuous (fun a : B => signatureConjugation n r a)
  simp only [signatureConjugation_apply]
  fun_prop

private theorem signatureConjugation_exp (r : ℕ) (a : B) :
    signatureConjugation n r (exp a) = exp (signatureConjugation n r a) := by
  rw [signatureConjugation_apply, signatureConjugation_apply]
  exact (Matrix.exp_units_conj (signatureUnit n r) a).symm

private theorem signatureConjugation_star_eq_inv (r : ℕ) (a : Bˣ)
    (ha : (a : B) * signatureAdjoint n r a = 1) :
    signatureConjugation n r (star (a : B)) = ((a⁻¹ : Bˣ) : B) := by
  rw [signatureConjugation_apply]
  change (a : B) * (signatureMatrix n r * star (a : B) * signatureMatrix n r) = 1 at ha
  exact a.isUnit.mul_left_cancel (ha.trans (Units.mul_inv a).symm)

private theorem matrix_mul_star_eq_one_iff (r : ℕ) (a : Bˣ)
    (ha : (a : B) * signatureAdjoint n r a = 1) :
    (a : B) * star (a : B) = 1 ↔ (a : B) * signatureMatrix n r = signatureMatrix n r * a := by
  set J := signatureMatrix n r with hJdef
  have hJ : J * J = 1 := signatureMatrix_sq n r
  have hsJ : star J = J := signatureMatrix_star n r
  have he := signatureConjugation_star_eq_inv r a ha
  rw [signatureConjugation_apply] at he
  change J * star (a : B) * J = ((a⁻¹ : Bˣ) : B) at he
  constructor
  · intro h
    have hi : star (a : B) = ((a⁻¹ : Bˣ) : B) :=
      a.isUnit.mul_left_cancel (h.trans (Units.mul_inv a).symm)
    have he' : J * star (a : B) = star (a : B) * J := by
      have hm := congrArg (fun x : B => x * J) (he.trans hi.symm)
      simpa only [mul_assoc, hJ, mul_one] using hm
    simpa only [star_mul, hsJ, star_star] using congrArg star he'
  · intro h
    have hs : star (a : B) * J = J * star (a : B) := by
      simpa only [star_mul, hsJ] using congrArg star h.symm
    have hj : J * star (a : B) * J = star (a : B) := by
      rw [← hs, mul_assoc, hJ, mul_one]
    rw [← hj, he, Units.mul_inv]

/-- The Harris norm-one compact subgroup consists of the ordinary unitary matrices in
all archimedean factors of the actual norm-one group. -/
theorem mem_harrisUnitaryCompact_iff (g : G₁) : g ∈ Kc ↔
    ∀ i : I, g.val.val i * star (g.val.val i) = 1 := by
  constructor
  · intro hk i
    apply (matrix_mul_star_eq_one_iff (if i = d then n - 1 else n) (harrisUnitaryMatrix i g)
      (harrisUnitaryMatrix_condition i g)).mpr
    by_cases h : i = d
    · subst i
      have hc := harrisKInfinity_commute n I d hk
      simp only [ite_true]
      exact hc
    · simp [h, signatureMatrix_self]
  · intro h
    have hc := (matrix_mul_star_eq_one_iff (if d = d then n - 1 else n) (harrisUnitaryMatrix d g)
      (harrisUnitaryMatrix_condition d g)).mp (h d)
    simp only [ite_true] at hc
    exact mem_harrisKInfinity_of_commute d hc

/-- The compact subgroup has its inherited compact topology. -/
theorem isCompact_harrisUnitaryCompact : IsCompact (Kc : Set G₁) :=
  isCompact_iff_compactSpace.mpr (compactSpace_harrisUnitaryCompact n I d)

/-- The real norm-one group is a closed subgroup of the locally compact matrix-unit group. -/
theorem locallyCompactSpace_harrisUnitaryGroup [Finite I] : LocallyCompactSpace G₁ := by
  let : Fintype I := Fintype.ofFinite I
  have hσ : Continuous (σ : M → M) := by
    apply continuous_pi
    intro i
    change Continuous fun a : M => signatureMatrix n (if i = d then n - 1 else n) * star (a i) * signatureMatrix n (if i = d then n - 1 else n)
    exact (continuous_const.mul ((continuous_apply i).star)).mul continuous_const
  have hc : IsClosed ((σ).unitary : Set Mˣ) := by
    change IsClosed {u : Mˣ | u ∈ (σ).unitary}
    simp only [(σ).mem_unitary_iff]
    exact isClosed_eq (Units.continuous_val.mul (hσ.comp Units.continuous_val)) continuous_const
  exact hc.isClosedEmbedding_subtypeVal.locallyCompactSpace

private def polarLog (g : G₁) (i : I) : B := CFC.log (g.val.val i * star (g.val.val i))

private theorem polarLog_selfAdjoint (g : G₁) (i : I) : IsSelfAdjoint (polarLog g i) :=
  IsSelfAdjoint.log

private theorem strictlyPositive_polarMatrix (a : Bˣ) :
    IsStrictlyPositive ((a : B) * star (a : B)) :=
  (a.isUnit.mul a.isUnit.star).isStrictlyPositive (mul_star_self_nonneg _)

private theorem signatureConjugation_polarLog (g : G₁) (i : I) :
    signatureConjugation n (if i = d then n - 1 else n) (polarLog g i) = -polarLog g i := by
  let a := harrisUnitaryMatrix i g
  let q : B := (a : B) * star (a : B)
  have hq : IsStrictlyPositive q := strictlyPositive_polarMatrix a
  have hqexp : exp (CFC.log q) = q := CFC.exp_log q hq
  have hθa := signatureConjugation_star_eq_inv (if i = d then n - 1 else n) a
    (harrisUnitaryMatrix_condition i g)
  set θ := signatureConjugation n (if i = d then n - 1 else n) with hθdef
  have hθa' : θ (a : B) = star ((a⁻¹ : Bˣ) : B) := by
    simpa only [map_star, star_star] using congrArg star hθa
  have hθq : θ q * q = 1 := by
    change θ ((a : B) * star (a : B)) * ((a : B) * star (a : B)) = 1
    rw [map_mul, hθa', hθa]
    calc
      _ = star ((a⁻¹ : Bˣ) : B) * (((a⁻¹ : Bˣ) : B) * a) * star (a : B) := by
        simp only [mul_assoc]
      _ = 1 := by rw [Units.inv_mul, mul_one, ← star_mul, Units.mul_inv, star_one]
  have heq : θ q = exp (-CFC.log q) := hq.isUnit.mul_right_cancel (by
    calc θ q * q = 1 := hθq
         _ = exp (-CFC.log q) * exp (CFC.log q) := by
           rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (CFC.log q)).neg_left, neg_add_cancel, exp_zero]
         _ = exp (-CFC.log q) * q := by rw [hqexp])
  have hθqsa : IsSelfAdjoint (θ q) := by
    change star (θ q) = θ q
    rw [← map_star, hq.nonneg.isSelfAdjoint.star_eq]
  have hcont : ContinuousOn Real.log (spectrum ℝ q) :=
    Real.continuousOn_log.mono (spectrum.subset_singleton_zero_compl ℝ hq.isUnit)
  change θ (CFC.log q) = -CFC.log q
  calc
    θ (CFC.log q) = CFC.log (θ q) := StarAlgHomClass.map_cfc θ Real.log q hcont
      (continuous_signatureConjugation _) hq.nonneg.isSelfAdjoint hθqsa
    _ = -CFC.log q := by rw [heq, CFC.log_exp _ (IsSelfAdjoint.log (a := q)).neg]

private theorem continuous_polarLog (i : I) : Continuous fun g : G₁ => polarLog g i := by
  have h : Continuous fun g : G₁ => g.val.val i :=
    (continuous_apply i).comp (Units.continuous_val.comp continuous_subtype_val)
  apply CFC.continuousOn_log.comp_continuous (h.mul h.star)
  intro g
  have hq := strictlyPositive_polarMatrix (harrisUnitaryMatrix i g)
  exact ⟨hq.nonneg.isSelfAdjoint, hq.isUnit⟩

private def polarStep (t : ℝ) (g : G₁) : G₁ := by
  let x (i : I) := t • polarLog g i
  let a : Mˣ :=
    { val := fun i => exp (x i)
      inv := fun i => exp (-x i)
      val_inv := funext fun i => by
        change exp (x i) * exp (-x i) = 1
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (x i)).neg_right, add_neg_cancel, exp_zero]
      inv_val := funext fun i => by
        change exp (-x i) * exp (x i) = 1
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (x i)).neg_left, neg_add_cancel, exp_zero] }
  refine ⟨a, ((σ).mem_unitary_iff a).mpr ?_⟩
  funext i
  have hself : star (x i) = x i := by
    change star (t • polarLog g i) = t • polarLog g i
    rw [star_smul, star_trivial, (polarLog_selfAdjoint g i).star_eq]
  have hθ : signatureConjugation n (if i = d then n - 1 else n) (x i) = -x i := by
    change signatureConjugation n (if i = d then n - 1 else n) (t • polarLog g i) =
      -(t • polarLog g i)
    rw [map_smul, signatureConjugation_polarLog, smul_neg]
  change exp (x i) * (signatureMatrix n (if i = d then n - 1 else n) * star (exp (x i)) * signatureMatrix n (if i = d then n - 1 else n)) = 1
  rw [star_exp, hself, ← signatureConjugation_apply, signatureConjugation_exp,
    hθ, ← Matrix.exp_add_of_commute _ _ (Commute.refl (x i)).neg_right, add_neg_cancel, exp_zero]

private theorem continuous_polarStep : Continuous (fun p : ℝ × G₁ => polarStep p.1 p.2) := by
  have h (i : I) : Continuous (fun p : ℝ × G₁ => p.1 • polarLog p.2 i) :=
    continuous_fst.smul ((continuous_polarLog i).comp continuous_snd)
  apply Continuous.subtype_mk
  exact Units.continuous_iff.mpr
    ⟨continuous_pi fun i => (continuous_matrixExp n).comp (h i),
      continuous_pi fun i => (continuous_matrixExp n).comp (h i).neg⟩

private theorem polarStep_respects (t : ℝ) (a b : G₁) (h : a⁻¹ * b ∈ Kc) :
    polarStep t a = polarStep t b := by
  let k := a⁻¹ * b
  have hk (i : I) := (mem_harrisUnitaryCompact_iff k).mp h i
  have hmul : a * k = b := by simp [k]
  apply Subtype.ext
  apply Units.ext
  funext i
  change exp (t • polarLog a i) = exp (t • polarLog b i)
  have eq : polarLog b i = polarLog a i := by
    rw [← hmul]
    change CFC.log ((a.val.val i * k.val.val i) * star (a.val.val i * k.val.val i)) = _
    rw [star_mul, mul_assoc (a.val.val i), ← mul_assoc (k.val.val i), hk, one_mul]
    rfl
  rw [eq]

private theorem polarStep_zero (g : G₁) : polarStep 0 g = 1 := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change exp ((0 : ℝ) • polarLog g i) = 1
  rw [zero_smul, exp_zero]

private theorem polarStep_half (g : G₁) :
    (QuotientGroup.mk (polarStep (1 / 2) g) : X₁) = QuotientGroup.mk g := by
  let p := polarStep (1 / 2) g
  apply QuotientGroup.eq.mpr
  apply (mem_harrisUnitaryCompact_iff (p⁻¹ * g)).mpr
  intro i
  let a := harrisUnitaryMatrix i g
  let y := (1 / 2 : ℝ) • polarLog g i
  have hqexp : exp (CFC.log ((a : B) * star (a : B))) = (a : B) * star (a : B) :=
    CFC.exp_log _ (strictlyPositive_polarMatrix a)
  have htwo : y + y = polarLog g i := by
    change (1 / 2 : ℝ) • polarLog g i + (1 / 2 : ℝ) • polarLog g i = polarLog g i
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hstar : star (-y) = -y := by
    simp only [y, star_neg, star_smul, star_trivial, (polarLog_selfAdjoint g i).star_eq]
  change (exp (-y) * (a : B)) * star (exp (-y) * (a : B)) = 1
  rw [star_mul, star_exp, hstar, mul_assoc (exp (-y)), ← mul_assoc (a : B), ← hqexp]
  change exp (-y) * (exp (polarLog g i) * exp (-y)) = 1
  rw [← htwo, Matrix.exp_add_of_commute _ _ (Commute.refl y), mul_assoc (exp y),
    ← Matrix.exp_add_of_commute _ _ (Commute.refl y).neg_right, add_neg_cancel, exp_zero, mul_one,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl y).neg_left, neg_add_cancel, exp_zero]

/-- The Harris norm-one domain contracts by taking the real matrix logarithm of `g g*`,
scaling it, and exponentiating back into the norm-one group. -/
theorem contractibleSpace_harrisUnitaryDomain : ContractibleSpace X₁ := by
  let q : G₁ → X₁ := QuotientGroup.mk
  let f (p : unitInterval × X₁) : X₁ := Quotient.liftOn' p.2
    (fun g => q (polarStep ((p.1 : ℝ) / 2) g)) fun a b h =>
      congrArg q (polarStep_respects _ a b (QuotientGroup.leftRel_apply.mp h))
  have hf : Continuous f := by
    rw [← (IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk (N := Kc))).continuous_comp_iff]
    exact QuotientGroup.continuous_mk.comp (continuous_polarStep.comp
      (((continuous_subtype_val.comp continuous_fst).div_const 2).prodMk continuous_snd))
  apply (contractible_iff_id_nullhomotopic X₁).mpr
  refine ⟨q 1, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change q (polarStep ((0 : ℝ) / 2) g) = q 1
      rw [zero_div, polarStep_zero]
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g => exact polarStep_half g

end Langlands.Shimura
