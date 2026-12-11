import Langlands.Shimura.PEL.HarrisKottwitzCoefficientCentre
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.Coefficients.AlgebraicOrbitContinuityProof
import Langlands.Shimura.Coefficients.AlgebraicTopology
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Matrix.Basis

/-! # Continuity and unitarity of the Harris coefficient character on the section -/

noncomputable section

open Algebra NumberField Set
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

universe u v w a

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
local notation "B" => ℝ ⊗[ℚ] A
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "T" => ((E →+* ℝ) → Circle)
local notation "Z₁" => (Subgroup.center G ⊓ normOne σ : Subgroup G)

private theorem matrix_mem_center (z : Subgroup.center G) (τ : E →+* ℝ) :
    D.realMatrixEquiv C z.val.realElement τ ∈ Set.center M := by
  apply Semigroup.mem_center_iff.mpr
  intro x
  let e := D.realMatrixEquiv C
  let y := e.symm (fun _ => x)
  have he := (realElement_commute_of_mem_center D C z y).map e
  have h := congrFun he.eq τ
  simp only [Pi.mul_apply, y, AlgEquiv.apply_symm_apply] at h
  exact h.symm

private def circleUnits (z : T) : ((E →+* ℝ) → M)ˣ :=
  MulEquiv.piUnits.symm fun τ => Units.map (Matrix.scalar (Fin n)).toMonoidHom (Circle.toUnits (z τ))

private theorem circleUnits_val (z : T) (τ : E →+* ℝ) :
    ((circleUnits (n := n) z).val : (E →+* ℝ) → M) τ = Matrix.scalar (Fin n) (z τ : ℂ) :=
  rfl

private def circlePoint (z : T) : G := by
  let e := D.realMatrixEquiv C
  let u := Units.map e.symm.toMonoidHom (circleUnits z)
  refine ⟨(u, 1), ((AlgebraInvolution.baseChange σ ℝ).mem_similitudes_iff _).mpr ?_⟩
  change (u : B) * (AlgebraInvolution.baseChange σ ℝ) (u : B) = algebraMap ℝ B 1
  apply e.injective
  change D.realMatrixEquiv C (_ * _) = D.realMatrixEquiv C (algebraMap ℝ B 1)
  rw [map_mul, D.realMatrixEquiv_involution, map_one, map_one]
  funext τ
  change (e (e.symm (circleUnits (n := n) z).val)) τ *
    signatureAdjoint n (if τ = C.distinguished then n - 1 else n)
      (e (e.symm (circleUnits (n := n) z).val) τ) = 1
  rw [AlgEquiv.apply_symm_apply, circleUnits_val, Matrix.scalar_apply,
    signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, Complex.star_def, Complex.mul_conj, Circle.normSq_coe,
    Matrix.one_apply]

@[simp] private theorem multiplier_circlePoint (z : T) : multiplier σ (circlePoint D C z) = 1 := rfl

private theorem circlePoint_realMatrix (z : T) :
    D.realMatrixEquiv C (circlePoint D C z).realElement =
      fun τ => Matrix.scalar (Fin n) (z τ : ℂ) := by
  change D.realMatrixEquiv C ((D.realMatrixEquiv C).symm (circleUnits (n := n) z).val) = _
  rw [AlgEquiv.apply_symm_apply]
  funext τ
  exact circleUnits_val z τ

private theorem circlePoint_mem_centre (z : T) : circlePoint D C z ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply (D.realMatrixEquiv C).injective
    change D.realMatrixEquiv C (g.realElement * (circlePoint D C z).realElement) =
      D.realMatrixEquiv C ((circlePoint D C z).realElement * g.realElement)
    rw [map_mul, map_mul, circlePoint_realMatrix]
    funext τ
    exact (Matrix.scalar_commute (z τ : ℂ)
      (fun t => show Commute (z τ : ℂ) t from mul_comm _ _) _).eq.symm
  · exact mul_comm _ _

private theorem exists_circlePoint_eq (g : Z₁) : ∃ z : T, circlePoint D C z = g.val := by
  let e := D.realMatrixEquiv C
  have hg (τ : E →+* ℝ) : e g.val.realElement τ ∈ Set.range (Matrix.scalar (Fin n)) := by
    rw [← Matrix.center_eq_range]
    exact matrix_mem_center D C ⟨g.val, g.property.1⟩ τ
  choose c hc using hg
  have hν (τ : E →+* ℝ) : Complex.normSq (c τ) = (multiplier σ g.val : ℝ) := by
    have h := ((AlgebraInvolution.baseChange σ ℝ).mem_similitudes_iff g.val.val).mp g.val.property
    change g.val.realElement * (AlgebraInvolution.baseChange σ ℝ) g.val.realElement =
      algebraMap ℝ B (multiplier σ g.val : ℝ) at h
    have he := congrArg (fun x : B => D.realMatrixEquiv C x τ) h
    simp only [map_mul, Pi.mul_apply, AlgEquiv.commutes, Pi.algebraMap_apply,
      D.realMatrixEquiv_involution] at he
    change e g.val.realElement τ * signatureAdjoint n (if τ = C.distinguished then n - 1 else n)
      (e g.val.realElement τ) = _ at he
    have hscalar : e g.val.realElement τ = Matrix.scalar (Fin n) (c τ) := (hc τ).symm
    rw [hscalar, Matrix.scalar_apply, signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal] at he
    let i : Fin n := ⟨0, by have := D.rank_gt_one; omega⟩
    have he' := congrArg (fun x : M => x i i) he
    exact Complex.ofReal_injective (by
      simpa only [Matrix.diagonal_apply_eq, Complex.star_def, Complex.mul_conj,
        Matrix.algebraMap_matrix_apply, if_pos rfl, ite_true, Complex.coe_algebraMap] using he')
  have hpos : 0 < (multiplier σ g.val : ℝ) := by
    have hn := (Complex.normSq_nonneg (c C.distinguished))
    rw [hν] at hn
    exact lt_of_le_of_ne hn (multiplier σ g.val).ne_zero.symm
  have hmult : multiplier σ g.val = 1 := by
    apply Units.ext
    have hsq : (multiplier σ g.val) ^ 2 = 1 := g.property.2
    have h : (multiplier σ g.val : ℝ) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun r : ℝˣ => (r : ℝ)) hsq
    change (multiplier σ g.val : ℝ) = 1
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith)
  let z (τ : E →+* ℝ) : Circle := ⟨c τ, by
    change c τ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    have h := hν τ
    rw [hmult, Units.val_one, Complex.normSq_eq_norm_sq] at h
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (c τ)])⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply e.injective
    change D.realMatrixEquiv C (circlePoint D C z).realElement = D.realMatrixEquiv C g.val.realElement
    rw [circlePoint_realMatrix]
    exact funext hc
  · exact (multiplier_circlePoint D C z).trans hmult.symm

private theorem continuous_circlePoint : Continuous (circlePoint D C) := by
  let : Module.Finite ℚ A := D.finite_rat
  let e := D.realMatrixEquiv C
  let : TopologicalSpace B := moduleTopology ℝ B
  let : ContinuousAdd B := ModuleTopology.continuousAdd ℝ B
  let : ContinuousSMul ℝ B := ModuleTopology.continuousSMul ℝ B
  have hs : Continuous (Matrix.scalar (Fin n) : ℂ → M) :=
    continuous_matrix fun i j => by
      by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, h, continuous_id',
        continuous_const]
  have hζ : Continuous Circle.toUnits := by
    rw [Units.continuous_iff]
    refine ⟨continuous_subtype_val, ?_⟩
    have hinv := (continuous_subtype_val : Continuous ((↑) : Circle → ℂ)).inv₀ Circle.coe_ne_zero
    first
      | exact hinv
      | (convert hinv using 2 with z; simp [Circle.toUnits, unitSphereToUnits])
  let j := (Matrix.scalar (Fin n) : ℂ →+* M).toMonoidHom
  have hj : Continuous j := hs
  have hu : Continuous (Units.map j ∘ Circle.toUnits) := (hj.units_map j).comp hζ
  have hU : Continuous (circleUnits : T → ((E →+* ℝ) → M)ˣ) :=
    ContinuousMulEquiv.piUnits.symm.continuous.comp
      (continuous_pi fun τ => hu.comp (continuous_apply τ))
  have he : Continuous e.symm := by
    have : IsModuleTopology ℝ ((E →+* ℝ) → M) := isModuleTopologyOfFiniteDimensional
    exact IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  exact (((he.units_map _).comp hU).prodMk continuous_const).subtype_mk _

include C in
/-- The full real centre meets the norm-one group in a compact subgroup. -/
theorem compactSpace_centreNormOne : CompactSpace Z₁ := by
  let f (z : T) : Z₁ := ⟨circlePoint D C z, circlePoint_mem_centre D C z, by
    change (multiplier σ (circlePoint D C z)) ^ 2 = 1
    simp⟩
  have hf : Continuous f := (continuous_circlePoint D C).subtype_mk _
  have hsurj : Function.Surjective f := fun g =>
    let ⟨z, hz⟩ := exists_circlePoint_eq D C g
    ⟨z, Subtype.ext hz⟩
  exact ⟨(Set.range_eq_univ.mpr hsurj) ▸ isCompact_range hf⟩

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The coefficient character is continuous as a character to `ℂˣ`. -/
theorem continuous_coefficientCharacter (hirr : IsIrreducibleCoefficient D ρ)
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ) : Continuous χ := by
  let : Module.Finite ℚ A := D.finite_rat
  let V := ℂ ⊗[L] W
  let : TopologicalSpace V := moduleTopology ℂ V
  let π : Representation ℂ ((D.rationalInvolution.baseChange L).Points ℂ) V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ)
  haveI := (Representation.irreducible_iff_isSimpleModule_asModule π).mp hirr
  let : Nontrivial V := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ ((D.rationalInvolution.baseChange L).Points ℂ)) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have hchange : Continuous (AlgebraInvolution.pointsMap σ j) :=
    AlgebraInvolution.continuous_pointsMap σ j Complex.continuous_ofReal
  have htower : Continuous (AlgebraInvolution.towerPoints σ L ℂ) :=
    AlgebraInvolution.continuous_towerPoints σ L ℂ
  have hc : Continuous fun z : Subgroup.center G => ℓ (D.coefficientRepresentation ρ z v) :=
    (IsModuleTopology.continuous_of_linearMap ℓ).comp
      ((ρ.continuous_act v).comp (htower.comp (hchange.comp continuous_subtype_val)))
  have hval (z : Subgroup.center G) : ℓ (D.coefficientRepresentation ρ z v) = (χ z : ℂ) := by
    rw [hχ z v, map_smul, hℓ, smul_eq_mul, mul_one]
  simp_rw [hval] at hc
  rw [Units.continuous_iff]
  refine ⟨hc, ?_⟩
  change Continuous fun z : Subgroup.center G => (((χ z)⁻¹ : ℂˣ) : ℂ)
  simp_rw [Units.val_inv_eq_inv_val]
  exact hc.inv₀ (fun z => (χ z).ne_zero)

include C in
/-- The coefficient character is unitary on the compact centre of the section. -/
theorem norm_coefficientCharacter_eq_one (hirr : IsIrreducibleCoefficient D ρ)
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ) (z : Subgroup.center G)
    (hz : z.val ∈ normOne σ) : ‖(χ z : ℂ)‖ = 1 := by
  let : CompactSpace Z₁ := compactSpace_centreNormOne D C
  let j : Z₁ →* Subgroup.center G := Subgroup.inclusion inf_le_left
  let ψ := χ.comp j
  let N (g : Z₁) : ℝ := ‖(ψ g : ℂ)‖
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hc : Continuous N := (Units.continuous_val.comp
    ((continuous_coefficientCharacter D ρ hirr χ hχ).comp hj)).norm
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Z₁)) hc.continuousOn
  have hpos (g : Z₁) : 0 < N g := norm_pos_iff.mpr (ψ g).ne_zero
  have hmul (g k : Z₁) : N (g * k) = N g * N k := by
    simp only [N, map_mul, Units.val_mul, norm_mul]
  have hle (g : Z₁) : N g ≤ 1 := by
    apply le_of_mul_le_mul_right _ (hpos a)
    simpa only [one_mul, hmul] using (isMaxOn_iff.mp ha) (g * a) (mem_univ _)
  have hone (g : Z₁) : N g = 1 := by
    have he : N g * N g⁻¹ = 1 := by
      rw [← hmul, mul_inv_cancel]
      simp [N, ψ]
    have h := mul_le_mul_of_nonneg_left (hle g⁻¹) (hpos g).le
    rw [he, mul_one] at h
    exact (hle g).antisymm h
  exact hone ⟨z.val, z.property, hz⟩

omit [FiniteDimensional L W] in
/-- The norm-one centre is compact, and every irreducible coefficient
character is continuous and unitary on this subgroup. -/
def HarrisKottwitzCentreNormalizationStatement : Prop :=
  have := ‹IsScalarTower E F A›;
  CompactSpace Z₁ ∧
    (∀ [FiniteDimensional L W], IsIrreducibleCoefficient D ρ →
      ∀ (χ : Subgroup.center G →* ℂˣ), HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
        Continuous χ ∧ ∀ z : Subgroup.center G, z.val ∈ normOne σ → ‖(χ z : ℂ)‖ = 1)

include C in
omit [FiniteDimensional L W] in
theorem harrisKottwitzCentreNormalization : HarrisKottwitzCentreNormalizationStatement D ρ :=
  ⟨compactSpace_centreNormOne D C, fun hirr χ hχ =>
    ⟨continuous_coefficientCharacter D ρ hirr χ hχ,
      norm_coefficientCharacter_eq_one D C ρ hirr χ hχ⟩⟩

end Langlands.Shimura.KottwitzReal
