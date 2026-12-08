import Langlands.Shimura.PEL.HarrisSignedInducedAction
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientCentre
import Langlands.Shimura.PEL.HarrisKottwitzDualIntegralWeight

/-! # The norm-one central character of the rank-two induced action

See the paired Markdown.
-/

noncomputable section

open Algebra NumberField Langlands.Archimedean.Kostant
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A 2)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)

local notation "I" => E →+* ℝ
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "H" => normOneUnitary σ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- The diagonal entry that gives the scalar matrix of a central real point
at the distinguished place. -/
def harrisSignedCentreScalar (z : Subgroup.center G) : ℂ :=
  pointMatrices D C z.val C.distinguished 0 0

private theorem exists_circle_of_signedNormOneCentre
    (z : Subgroup.center G) (hz : z.val ∈ normOne σ) :
    ∃ c : Circle, multiplier σ z.val = 1 ∧
      pointMatrices D C z.val C.distinguished = (c : ℂ) • 1 := by
  let e := D.realMatrixEquiv C
  have hzM : pointMatrices D C z.val C.distinguished ∈ Set.center M := by
    change e z.val.realElement C.distinguished ∈ Set.center M
    apply Semigroup.mem_center_iff.mpr
    intro x
    have h := (realElement_commute_of_mem_center D C z (e.symm (fun _ => x))).map e
    simpa only [Pi.mul_apply, AlgEquiv.apply_symm_apply] using
      (congrFun h.eq C.distinguished).symm
  rw [Matrix.center_eq_range] at hzM
  obtain ⟨a, ha⟩ := hzM
  let c := harrisSignedCentreScalar D C z
  have hca : c = a := by
    change pointMatrices D C z.val C.distinguished 0 0 = a
    rw [← ha, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have hc : Matrix.scalar (Fin 2) c = pointMatrices D C z.val C.distinguished :=
    (congrArg (Matrix.scalar (Fin 2)) hca).trans ha
  have he := congrFun (pointMatrices_similitude D C z.val) C.distinguished
  change pointMatrices D C z.val C.distinguished * signatureAdjoint 2
    (if C.distinguished = C.distinguished then 2 - 1 else 2)
    (pointMatrices D C z.val C.distinguished) = algebraMap ℝ M (multiplier σ z.val : ℝ) at he
  rw [← hc, Matrix.scalar_apply, signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal] at he
  have hnorm : Complex.normSq c = (multiplier σ z.val : ℝ) := Complex.ofReal_injective (by
    simpa only [Matrix.diagonal_apply_eq, Complex.star_def, Complex.mul_conj,
      Matrix.algebraMap_matrix_apply, ite_true, Complex.coe_algebraMap] using
      congrArg (fun m : M => m 0 0) he)
  have hsq : (multiplier σ z.val : ℝ) ^ 2 = 1 := by
    have h : multiplier σ z.val ^ 2 = 1 := hz
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝˣ => (r : ℝ)) h
  have hν : multiplier σ z.val = 1 := by
    apply Units.ext
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [Complex.normSq_nonneg c])
  refine ⟨⟨c, ?_⟩, hν, ?_⟩
  · change c ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    rw [hν, Units.val_one, Complex.normSq_eq_norm_sq] at hnorm
    exact (sq_eq_one_iff.mp hnorm).resolve_right (by linarith [norm_nonneg c])
  · simpa only [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal] using hc.symm

variable (hplace : ∀ i : E →+* ℝ, i = C.distinguished)
  {J : Type} [Fintype J] (eI : (E →+* ℝ) ≃ J)
  (wt : Fin 2 → ℤ) (hwt : Antitone wt)
  (ew : {i : J // i ≠ eI C.distinguished} → Fin 2 → ℕ)
  (cw : {i : J // i ≠ eI C.distinguished} → ℤ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "η" => harrisNormOneUnitaryChart D C eI
local notation "δ" => harrisSinglePlace_reindex D C hplace eI
local notation "r" => harrisSignedExchange D C hplace
local notation "θ" => harrisUnitaryConj (harrisExchangeSimilitude δ)
local notation "V" => HarrisCompactTensorSpace wt hwt ew
local notation "T" => harrisCompactTensorDiscreteSeries (m := 0) wt hwt (d := eI C.distinguished) ew cw

set_option maxHeartbeats 600000 in
/-- The signed induced action has the inverse coefficient character on the norm-one
centre when the ball weight and dual coefficient weight have the same sum. -/
theorem harrisSignedInducedAction_centralCharacter
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (f : Module.Dual ℂ (ℂ ⊗[L] W)) (wtD : I → Fin 2 → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wtD i p : ℂ)) f)
    (hB : ∑ j, wt j = ∑ p, wtD C.distinguished p)
    (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : PiLp 2 (fun _ : Fin 2 => V)) :
    harrisSignedInducedAction D C hplace eI wt hwt ew cw ⟨z.val, hz⟩ x = (χ⁻¹ z : ℂ) • x := by
  obtain ⟨c, hν, hzM⟩ := exists_circle_of_signedNormOneCentre D C z hz
  have hweight := inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight D C ρ χ hχ
    f wtD hf z hν C.distinguished c (fun i => by
      rw [hplace i, ite_eq_left rfl]
      exact hzM)
  let g : H := ⟨⟨z.val, hz⟩, hν⟩
  have hconj : r * g.val * r⁻¹ = g.val := by
    apply Subtype.ext
    change (r).val * z.val * (r).val⁻¹ = z.val
    rw [Subgroup.mem_center_iff.mp z.property (r).val, mul_assoc, mul_inv_cancel, mul_one]
  have hg : r * g.val * r⁻¹ ∈ H := hconj.symm ▸ g.property
  have hfix : θ (η g) = η g :=
    (harrisNormOneUnitaryChart_exchange_conj D C eI δ r
      (harrisSignedExchange_matrix D C hplace) g hg).symm.trans
      (congrArg (⇑(η)) (Subtype.ext hconj))
  have hscalar : ∀ j : J, (η g).val.val j = (Circle.toUnits c : ℂ) • 1 := by
    intro j
    rw [harrisNormOneUnitaryChart_component, hplace (eI.symm j)]
    exact hzM
  have : IsEmpty {j : J // j ≠ eI C.distinguished} := ⟨fun j => j.property (δ j.val)⟩
  have hT (y : V) : T (η g) y = (χ⁻¹ z : ℂ) • y := by
    rw [harrisCompactTensorDiscreteSeries_scalar wt hwt ew cw _ (fun _ => Circle.toUnits c) hscalar,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, hB]
    exact congrArg (fun b : ℂˣ => (b : ℂ) • y) hweight.symm
  change harrisSignedInducedAction D C hplace eI wt hwt ew cw g.val x = _
  rw [harrisSignedInducedAction_of_unitary, hfix, hT, hT]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

end Langlands.Shimura.KottwitzReal
