import Langlands.Global.RankinSelberg.RealStandardCompactShape
import Langlands.Global.RankinSelberg.RealStandardExponentProfile
import Langlands.Representation.Archimedean.BanachJetActions
import Langlands.Analysis.ClosedSubmoduleSmoothness
import Mathlib.Data.Nat.Choose.Sum

/-! # Taylor coefficients of real standard actions on a fixed compact carrier -/

noncomputable section

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealExponentDeformation BanachJetActions
open Filter
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

variable {n : ℕ}

local notation "G" => Langlands.GeneralLinear n ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation "I" => matrixModel ℝ n
local notation "Cₖ" => C(K, ℂ)
local notation:max "E" ds:max => Carrier n ds
local notation:max "R" ds:max => representation (n := n) ds

private local instance (ds : List RealBlock) : NormedAddCommGroup (E ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (ds : List RealBlock) : NormedSpace ℂ (E ds) :=
  (closureSubmodule (n := n) ds).normedSpace

private def identifyCarrier {ds es : List RealBlock} {a : Fin n → ℂ} {z : ℂ}
    (h : IsExponentShift n ds es a z) : E ds ≃L[ℂ] E es :=
  (LinearIsometryEquiv.ofEq _ _ (realStandardCompactShape n ds es h.rank h.rank' h.forward
    h.backward)).toContinuousLinearEquiv

private def transportedAction {ds es : List RealBlock} {a : Fin n → ℂ} {z : ℂ}
    (h : IsExponentShift n ds es a z) : G →* (E ds →L[ℂ] E ds) :=
  ((identifyCarrier h).symm.conjContinuousAlgEquiv.toAlgHom.toMonoidHom).comp (R es)

private theorem transportedAction_apply {ds es : List RealBlock} {a : Fin n → ℂ} {z : ℂ}
    (h : IsExponentShift n ds es a z) (g : G) (v : E ds) (k : K) :
    (transportedAction h g v).val k =
      Complex.exp (z * exponentLogProfile a g k) * (R ds g v).val k := by
  change extensionOfProfile es v.val (Unitary.toUnits k * g) = _
  rw [(realStandardExponentProfile n a).2 ds es z h.exponent,
    representation_apply]

private theorem exp_eval (b : Cₖ) (k : K) : (NormedSpace.exp b) k = Complex.exp (b k) := by
  let e := ContinuousMap.evalAlgHom ℂ ℂ k
  change e (NormedSpace.exp b) = _
  rw [NormedSpace.map_exp e (continuous_eval_const k), Complex.exp_eq_exp_ℂ]
  rfl

private theorem mul_pow_mem_of_exp_mem (S : Submodule ℂ Cₖ) (hS : IsClosed (S : Set Cₖ))
    (b u : Cₖ) (h : ∀ z : ℂ, NormedSpace.exp (z • b) * u ∈ S) (d : ℕ) :
    b ^ d * u ∈ S := by
  have hall (p : ℕ) (z : ℂ) : NormedSpace.exp (z • b) * (b ^ p * u) ∈ S := by
    induction p generalizing z with
    | zero => simpa using h z
    | succ p ih =>
      have hd := (hasDerivAt_exp_smul_const (𝕂 := ℂ) b z).mul_const (b ^ p * u)
      have hm := hS.mem_of_tendsto hd.tendsto_slope_zero
        (Eventually.of_forall fun t => S.smul_mem t⁻¹ (S.sub_mem (ih (z + t)) (ih z)))
      change (NormedSpace.exp (z • b) * b) * (b ^ p * u) ∈ S at hm
      simpa only [mul_assoc, pow_succ'] using hm
  simpa using hall d 0

variable {ds : List RealBlock} {a : Fin n → ℂ} {F : ℂ → List RealBlock}

private theorem coefficient_mem (hF : ∀ z, IsExponentShift n ds (F z) a z)
    (g : G) (d : ℕ) (v : E ds) :
    ((d.factorial : ℂ)⁻¹) • (exponentLogProfile a g ^ d * (R ds g v).val) ∈
      closureSubmodule (n := n) ds := by
  let S := closureSubmodule (n := n) ds
  apply S.smul_mem
  apply mul_pow_mem_of_exp_mem S (Submodule.isClosed_topologicalClosure _) _ _
  intro z
  have h : NormedSpace.exp (z • exponentLogProfile a g) * (R ds g v).val =
      (transportedAction (hF z) g v).val := by
    ext k
    rw [transportedAction_apply]
    change (NormedSpace.exp (z • exponentLogProfile a g)) k * (R ds g v).val k = _
    rw [exp_eval]
    rfl
  rw [h]
  exact (transportedAction (hF z) g v).prop

private def coefficient (hF : ∀ z, IsExponentShift n ds (F z) a z) (g : G) (d : ℕ) :
    E ds →L[ℂ] E ds :=
  let T : E ds →L[ℂ] Cₖ := (closureSubmodule (n := n) ds).subtypeL.comp (R ds g)
  (((d.factorial : ℂ)⁻¹) •
    ((ContinuousLinearMap.mul ℂ Cₖ (exponentLogProfile a g ^ d)).comp T)).codRestrict
      (closureSubmodule ds) (coefficient_mem hF g d)

private def expCoeff (b : ℂ) (d : ℕ) : ℂ := ((d.factorial : ℂ)⁻¹) * b ^ d

private theorem coefficient_apply (hF : ∀ z, IsExponentShift n ds (F z) a z)
    (g : G) (d : ℕ) (v : E ds) (k : K) :
    (coefficient hF g d v).val k =
      expCoeff (exponentLogProfile a g k) d * (R ds g v).val k := by
  change ((d.factorial : ℂ)⁻¹) * ((exponentLogProfile a g ^ d) k * (R ds g v).val k) = _
  rw [show (exponentLogProfile a g ^ d) k = (exponentLogProfile a g k) ^ d from
    map_pow (ContinuousMap.evalAlgHom ℂ ℂ k) _ _, expCoeff, mul_assoc]

private theorem cauchy_expCoeff (x y : ℂ) (d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), expCoeff x (d - j) * expCoeff y j) = expCoeff (x + y) d := by
  unfold expCoeff
  rw [add_comm x y, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : (d.choose j : ℂ) * (j.factorial : ℂ) * ((d - j).factorial : ℂ) = (d.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hne (m : ℕ) : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hne]
  rw [← h]
  ring

private theorem eq_of_exp_eq {b c : ℂ} (h : ∀ z : ℂ, Complex.exp (z * b) = Complex.exp (z * c)) :
    b = c := by
  have hd (r : ℂ) : HasDerivAt (fun z : ℂ => Complex.exp (z * r)) r 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const r).cexp)
  have hb := hd b
  rw [funext h] at hb
  exact hb.unique (hd c)

private def point (g : G) (k : K) : K :=
  PrincipalSeriesExtension.signedOrthogonalPart (Unitary.toUnits k * g)

private def baseWeight (ds : List RealBlock) (g : G) (k : K) : ℂ :=
  GramFormula.gramExpression (GramFormula.shiftedExponent n (GramFormula.realPositionExponent ds)) 1
    (GramFormula.complexify (Unitary.toUnits k * g : G).val)

private theorem base_apply (ds : List RealBlock) (g : G) (v : E ds) (k : K) :
    (R ds g v).val k = baseWeight ds g k * v.val (point g k) := rfl

private theorem coeff_one (hF : ∀ z, IsExponentShift n ds (F z) a z)
    (d : ℕ) (v : E ds) : coefficient hF 1 d v = if d = 0 then v else 0 := by
  apply Subtype.ext
  ext k
  rw [coefficient_apply, map_one, one_apply_eq_self]
  by_cases hv : v.val k = 0
  · rw [hv, mul_zero]
    split_ifs <;> simp_all
  · have he (z : ℂ) : Complex.exp (z * exponentLogProfile a 1 k) = Complex.exp (z * 0) := by
      have hz := transportedAction_apply (hF z) 1 v k
      simp only [map_one, one_apply_eq_self] at hz
      apply mul_right_cancel₀ hv
      simpa using hz.symm
    rw [eq_of_exp_eq he]
    by_cases hd : d = 0
    · simp [hd, expCoeff]
    · simp [hd, expCoeff, zero_pow hd]

private theorem coeff_mul (hF : ∀ z, IsExponentShift n ds (F z) a z)
    (g h : G) (d : ℕ) (v : E ds) :
    (∑ j ∈ Finset.range (d + 1), coefficient hF g (d - j) (coefficient hF h j v)) =
      coefficient hF (g * h) d v := by
  apply Subtype.ext
  ext k
  let x := exponentLogProfile a g k
  let y := exponentLogProfile a h (point g k)
  let w := exponentLogProfile a (g * h) k
  let u := (R ds (g * h) v).val k
  have hbase : baseWeight ds g k * (R ds h v).val (point g k) = u := by
    change baseWeight ds g k * (R ds h v).val (point g k) = (R ds (g * h) v).val k
    rw [← base_apply, map_mul, mul_apply_eq_comp]
  have hterm (j : ℕ) :
      (coefficient hF g (d - j) (coefficient hF h j v)).val k =
        (expCoeff x (d - j) * expCoeff y j) * u := by
    rw [coefficient_apply, base_apply ds g, coefficient_apply, ← hbase]
    dsimp only [x, y]
    ring
  change (ContinuousMap.evalCLM ℂ k) ((closureSubmodule (n := n) ds).subtypeL
    (∑ j ∈ Finset.range (d + 1), coefficient hF g (d - j) (coefficient hF h j v))) = _
  simp only [map_sum]
  change (∑ j ∈ Finset.range (d + 1), (coefficient hF g (d - j) (coefficient hF h j v)).val k) =
    (coefficient hF (g * h) d v).val k
  simp only [hterm, ← Finset.sum_mul, cauchy_expCoeff, coefficient_apply]
  change expCoeff (x + y) d * u = expCoeff w d * u
  by_cases hu : u = 0
  · simp [hu]
  · congr 2
    apply eq_of_exp_eq
    intro z
    have hz : Complex.exp (z * w) * u = Complex.exp (z * (x + y)) * u := by
      calc
        Complex.exp (z * w) * u = (transportedAction (hF z) (g * h) v).val k :=
          (transportedAction_apply (hF z) _ _ _).symm
        _ = (transportedAction (hF z) g (transportedAction (hF z) h v)).val k := by
          rw [map_mul, mul_apply_eq_comp]
        _ = Complex.exp (z * (x + y)) * u := by
          rw [transportedAction_apply, base_apply ds g, transportedAction_apply, ← hbase,
            mul_add, Complex.exp_add]
          dsimp only [x, y]
          ring
    exact (mul_right_cancel₀ hu hz).symm

private theorem coefficient_zero (hF : ∀ z, IsExponentShift n ds (F z) a z) (g : G) :
    coefficient hF g 0 = R ds g := by
  ext v k
  simp [coefficient_apply, expCoeff]

private theorem continuous_coefficient (hF : ∀ z, IsExponentShift n ds (F z) a z) (d : ℕ) :
    Continuous (fun p : G × E ds => coefficient hF p.1 d p.2) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun p : G × E ds =>
    ((d.factorial : ℂ)⁻¹) • (exponentLogProfile a p.1 ^ d * (R ds p.1 p.2).val))
  exact ((((contMDiff_exponentLogProfile a).continuous.comp continuous_fst).pow d).mul
    (continuous_subtype_val.comp (isContinuousRepresentation ds))).const_smul ((d.factorial : ℂ)⁻¹)

private theorem contMDiff_coefficient_orbit (hF : ∀ z, IsExponentShift n ds (F z) a z)
    (d : ℕ) (v : E ds) (hv : Archimedean.IsSmoothVector I (R ds) v) :
    ContMDiff I 𝓘(ℝ, E ds) ∞ (fun g => coefficient hF g d v) := by
  let i := ((closureSubmodule (n := n) ds).subtypeL).restrictScalars ℝ
  have horb : ContMDiff I 𝓘(ℝ, Cₖ) ∞ (fun g => (R ds g v).val) :=
    i.contMDiff.comp hv
  let U := Set.range (Units.val : G → M)
  let c := Units.isOpenEmbedding_val.toOpenPartialHomeomorph (Units.val : G → M)
  have hc : ContMDiffOn I I ∞ c.symm U :=
    contMDiffOn_isOpenEmbedding_symm («I» := I) Units.isOpenEmbedding_val
  have hval (g : G) : c.symm (g : M) = g :=
    Units.isOpenEmbedding_val.toOpenPartialHomeomorph_left_inv (Units.val : G → M)
  let f (y : M) := coefficient hF (c.symm y) d v
  have hl : ContDiffOn ℝ ∞ (fun y => exponentLogProfile a (c.symm y)) U :=
    (((contMDiff_exponentLogProfile a).contMDiffOn (s := Set.univ)).comp hc
      (fun _ _ => Set.mem_univ _)).contDiffOn
  have ho : ContDiffOn ℝ ∞ (fun y => (R ds (c.symm y) v).val) U :=
    ((horb.contMDiffOn (s := Set.univ)).comp hc (fun _ _ => Set.mem_univ _)).contDiffOn
  have hf : ContDiffOn ℝ ∞ (fun y => (f y).val) U := by
    let L : Cₖ →L[ℝ] Cₖ := ContinuousLinearMap.lsmul ℝ ℂ ((d.factorial : ℂ)⁻¹)
    exact L.contDiff.comp_contDiffOn ((hl.pow d).mul ho)
  have hs := Langlands.Analysis.contDiffOn_infty_of_closedSubmodule
    (p := (closureSubmodule (n := n) ds).restrictScalars ℝ)
    (Submodule.isClosed_topologicalClosure _) Units.isOpenEmbedding_val.isOpen_range hf
  refine (hs.contMDiffOn.comp_contMDiff (Units.contMDiff_val (n := ∞))
    (fun g : G => ⟨g, rfl⟩)).congr fun g => ?_
  change coefficient hF g d v = coefficient hF (c.symm (g : M)) d v
  rw [hval]

/-- A complex exponent family has Taylor coefficient actions on the fixed
compact Banach carrier, with jointly continuous coefficients and smooth
coefficient orbits of every smooth vector of the base action. -/
def RealStandardExponentActionStatement : Prop :=
  ∀ (n : ℕ) (ds : List RealBlock) (a : Fin n → ℂ) (F : ℂ → List RealBlock),
    (∀ z, IsExponentShift n ds (F z) a z) →
    ∃ ρ : Langlands.GeneralLinear n ℝ → ℕ → Carrier n ds →L[ℂ] Carrier n ds,
      IsCoefficientAction ρ ∧
      (∀ g, ρ g 0 = representation ds g) ∧
      (∀ g d v k, (ρ g d v).val k = ((d.factorial : ℂ)⁻¹) *
        (exponentLogProfile a g k ^ d * (representation ds g v).val k)) ∧
      (∀ d, Continuous (fun p : Langlands.GeneralLinear n ℝ × Carrier n ds => ρ p.1 d p.2)) ∧
      (∀ d v, Archimedean.IsSmoothVector (matrixModel ℝ n) (representation ds) v →
        ContMDiff (matrixModel ℝ n) 𝓘(ℝ, Carrier n ds) ∞ (fun g => ρ g d v))

theorem realStandardExponentAction : RealStandardExponentActionStatement := by
  intro n ds a F hF
  refine ⟨coefficient hF, ⟨coeff_one hF, coeff_mul hF⟩, coefficient_zero hF, ?_,
    continuous_coefficient hF, contMDiff_coefficient_orbit hF⟩
  intro g d v k
  rw [coefficient_apply, expCoeff, mul_assoc]

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
