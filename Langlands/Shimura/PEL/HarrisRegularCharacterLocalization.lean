import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace
import Langlands.BaseChange.RegularOrbitParameters
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units

/-! # Localization of the trace character on the regular Harris locus -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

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
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "J" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished

/-- The regular semisimple Harris locus is open in the real point topology. -/
theorem isOpen_isRegularSemisimple : IsOpen {γ : G | IsRegularSemisimple D C γ} := by
  have hτ (τ : E →+* ℝ) : Continuous (fun g : G => pointMatrixUnitAt D C g τ) :=
    Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
      ((continuous_apply τ).comp (continuous_pointMatrices D C))
  have heq : {γ : G | IsRegularSemisimple D C γ} =
      ⋂ τ : E →+* ℝ, (fun g : G => pointMatrixUnitAt D C g τ) ⁻¹'
        {m | Langlands.JacquetLanglands.IsRegularSemisimple m} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, IsRegularSemisimple]
    exact forall_congr' fun τ =>
      Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero
        (IsAlgClosed.splits _)
  rw [heq]
  exact isOpen_iInter_of_finite fun τ =>
    (Langlands.BaseChange.isOpen_regularSemisimple (F := ℂ) n).preimage (hτ τ)

/-- On the norm-one section the underlying matrices alone give a closed embedding. -/
theorem isClosedEmbedding_pointMatrices_normOne :
    IsClosedEmbedding (fun g : G₁ => pointMatrices D C g.val) := by
  let p (g : G₁) := pointMatrices D C g.val
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  let ν (x : M) : ℝ := ((x * J x) C.distinguished i i).re
  have hJ : Continuous (J : M → M) := ((J).linear).continuous_of_finiteDimensional
  have hν : Continuous ν :=
    Complex.continuous_re.comp
      ((continuous_apply i).comp ((continuous_apply i).comp
        ((continuous_apply C.distinguished).comp (continuous_id.mul hJ))))
  have hνp (g : G₁) : ν (p g) = (multiplier σ g.val : ℝ) := by
    unfold ν p
    rw [pointMatrices_similitude D C, Algebra.algebraMap_eq_smul_one]
    simp [Matrix.smul_apply, Complex.real_smul]
  have hνinv (g : G₁) : (multiplier σ g.val : ℝ)⁻¹ = (multiplier σ g.val : ℝ) :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_two, multiplier_sq_normOne D g])
  have hpInv (g : G₁) : p g⁻¹ = ν (p g) • J (p g) := by
    have hmul : p g * (ν (p g) • J (p g)) = 1 := by
      rw [mul_smul_comm, hνp, pointMatrices_similitude D C, Algebra.algebraMap_eq_smul_one,
        smul_smul, ← pow_two, multiplier_sq_normOne D g, one_smul]
    have hp : p g⁻¹ * p g = 1 := by
      change pointMatrices D C g.val⁻¹ * pointMatrices D C g.val = 1
      rw [← pointMatrices_mul D C, inv_mul_cancel]
      exact (D.realMatrixEquiv C).map_one
    calc
      p g⁻¹ = p g⁻¹ * (p g * (ν (p g) • J (p g))) := by rw [hmul, mul_one]
      _ = ν (p g) • J (p g) := by rw [← mul_assoc, hp, one_mul]
  let j (x : M) : (M × ℝ) × (M × ℝ)ᵐᵒᵖ := ((x, ν x), MulOpposite.op (ν x • J x, ν x))
  have hj : Continuous j :=
    (continuous_id.prodMk hν).prodMk (MulOpposite.continuous_op.comp ((hν.smul hJ).prodMk hν))
  have hjemb : IsEmbedding j := Function.LeftInverse.isEmbedding
    (f := fun y : (M × ℝ) × (M × ℝ)ᵐᵒᵖ => y.1.1) (fun _ => rfl)
    (continuous_fst.comp continuous_fst) hj
  have he := (Units.isClosedEmbedding_embedProduct (α := M × ℝ)).comp
    ((isClosedEmbedding_realPointMatrixUnit D C).comp
      (isClosed_normOne σ).isClosedEmbedding_subtypeVal)
  have heq : (fun g : G₁ => Units.embedProduct (M × ℝ) (realPointMatrixUnit D C g.val)) =
      j ∘ p := by
    funext g
    change ((realPointMatrixUnit D C g.val).val,
      MulOpposite.op ((realPointMatrixUnit D C g.val)⁻¹).val) =
        ((p g, ν (p g)), MulOpposite.op (ν (p g) • J (p g), ν (p g)))
    rw [← map_inv, realPointMatrixUnit_val, realPointMatrixUnit_val,
      ← hpInv, hνp, map_inv, Units.val_inv_eq_inv_val, hνinv]
    rfl
  exact IsClosedEmbedding.of_comp hjemb (heq ▸ he)

include C in
/-- Every neighbourhood on the norm-one section contains the support of a
smooth nonnegative bump equal to one at its centre. -/
theorem exists_normOne_smoothBump (x : G₁) {V : Set G₁} (hV : V ∈ 𝓝 x) :
    ∃ b : G₁ → ℝ, Continuous b ∧ IsSmoothOnNormOne σ (fun g => (b g : ℂ)) ∧
      HasCompactSupport b ∧ tsupport b ⊆ V ∧ (∀ g, 0 ≤ b g) ∧ b x = 1 := by
  let p (g : G₁) := pointMatrices D C g.val
  have hp : IsClosedEmbedding p := isClosedEmbedding_pointMatrices_normOne D C
  have : ProperSpace M := FiniteDimensional.proper ℝ M
  have : HasContDiffBump M := inferInstance
  obtain ⟨r, hr, hsub⟩ :=
    (hp.isInducing.basis_nhds (Metric.nhds_basis_closedBall (x := p x))).mem_iff.mp hV
  let b₀ : ContDiffBump (p x) := ⟨r / 2, r, by positivity, by linarith⟩
  let b : G₁ → ℝ := b₀.toFun ∘ p
  have hb : tsupport b ⊆ p ⁻¹' tsupport b₀ :=
    tsupport_comp_subset_preimage (f := p) b₀.toFun hp.continuous
  refine ⟨b, b₀.continuous.comp hp.continuous, ?_,
    b₀.hasCompactSupport.comp_isClosedEmbedding hp, hb.trans ?_,
    fun g => b₀.nonneg, b₀.one_of_mem_closedBall (Metric.mem_closedBall_self b₀.rIn_pos.le)⟩
  · intro d c g
    let l : (Fin d → ℝ) →ₗ[ℝ] M := (D.realMatrixEquiv C).toLinearMap.comp c.symm.toLinearMap
    refine ⟨univ, fun y => (b₀ (l y) : ℂ), isOpen_univ, mem_univ _,
      (Complex.ofRealCLM.contDiff.comp
        (b₀.contDiff.comp (LinearMap.toContinuousLinearMap l).contDiff)).contDiffOn, ?_⟩
    intro k _
    change (b₀ (p k) : ℂ) = (b₀ (l (c k.val.realElement)) : ℂ)
    simp [p, l, pointMatrices]
  · have hb₀ : tsupport b₀.toFun = Metric.closedBall (p x) r := b₀.tsupport_eq
    exact hb₀.symm ▸ hsub

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Two continuous regular-locus representatives with the inverse central
covariance agree at regular points if they agree as trace distributions. -/
theorem eqOn_of_regularCharacter_test_integrals_eq (hirr : IsIrreducibleCoefficient D ρ)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (μ : Measure G₁) [IsHaarMeasure μ] {Θ Ψ : G → ℂ}
    (hΘ : ContinuousOn Θ {γ | IsRegularSemisimple D C γ})
    (hΨ : ContinuousOn Ψ {γ | IsRegularSemisimple D C γ})
    (hcΘ : ∀ (z : Subgroup.center G) (g : G), Θ (z.val * g) = (χ⁻¹ z : ℂ) * Θ g)
    (hcΨ : ∀ (z : Subgroup.center G) (g : G), Ψ (z.val * g) = (χ⁻¹ z : ℂ) * Ψ g)
    (h : ∀ f : TestFunction σ χ,
      Integrable (fun g : G₁ => f.toFun g * (Θ g - Ψ g)) μ ∧
        (∫ g : G₁, f.toFun g * (Θ g - Ψ g) ∂μ) = 0) :
    EqOn Θ Ψ {γ | IsRegularSemisimple D C γ} := by
  let : Module.Finite ℚ A := D.finite_rat
  intro γ hγ
  by_contra hne
  let x := normalized σ γ
  let z := scalarCentral σ (scale σ γ)
  let c : ℂ := (χ⁻¹ z : ℂ)
  let A (g : G₁) := Θ (z.val * g.val) - Ψ (z.val * g.val)
  have hx : z.val * x.val = γ := scalarPoint_mul_normalized σ γ
  have hAx : A x ≠ 0 := by simpa only [A, hx, sub_ne_zero] using hne
  have hA : ContinuousAt A x := by
    have hc : ContinuousAt (fun g : G₁ => z.val * g.val) x :=
      (continuous_const.mul continuous_subtype_val).continuousAt
    have h₀ : z.val * x.val ∈ {γ : G | IsRegularSemisimple D C γ} := hx.symm ▸ hγ
    have hreg := (isOpen_isRegularSemisimple D C).mem_nhds h₀
    have hΘ' : ContinuousAt (fun g : G₁ => Θ (z.val * g.val)) x :=
      (hΘ.continuousAt hreg).comp' (f := fun g : G₁ => z.val * g.val) hc
    have hΨ' : ContinuousAt (fun g : G₁ => Ψ (z.val * g.val)) x :=
      (hΨ.continuousAt hreg).comp' (f := fun g : G₁ => z.val * g.val) hc
    exact hΘ'.sub hΨ'
  have hAc (g : G₁) : A g = c * (Θ g.val - Ψ g.val) := by
    simp only [A, hcΘ, hcΨ, c, mul_sub]
  let ℓ : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    ((ContinuousLinearMap.mul ℂ ℂ (star (A x))).restrictScalars ℝ)
  have hpos : 0 < ℓ (A x) := by
    change 0 < (starRingEnd ℂ (A x) * A x).re
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hAx
  have hℓA : ContinuousAt (fun g => ℓ (A g)) x := ℓ.continuous.continuousAt.comp' hA
  have hV : {g | 0 < ℓ (A g)} ∈ 𝓝 x := hℓA.eventually (Ioi_mem_nhds hpos)
  obtain ⟨b, hb, hbs, hbc, hB, hnonneg, hbx⟩ := exists_normOne_smoothBump D C x hV
  let f := TestFunction.ofNormOne_coefficientCharacter D C ρ hirr hχ _ hbs
    (hbc.comp_left Complex.ofReal_zero)
  let I (g : G₁) := f.toFun g.val * (Θ g.val - Ψ g.val)
  have hI : Integrable I μ := (h f).1
  have hJ : Integrable (fun g => c * I g) μ := hI.const_mul c
  have hpt (g : G₁) : ℓ (c * I g) = b g * ℓ (A g) := by
    have hfg : f.toFun g.val = (b g : ℂ) := by
      simp only [f, TestFunction.ofNormOne_coefficientCharacter, TestFunction.ofNormOne_apply]
    change ℓ (c * (f.toFun g.val * (Θ g.val - Ψ g.val))) = b g * ℓ (A g)
    rw [hfg, ← mul_assoc, mul_comm c, mul_assoc, ← hAc]
    exact ℓ.map_smul (b g) (A g)
  let j (g : G₁) := b g * ℓ (A g)
  have hj : Integrable j μ := (ℓ.integrable_comp hJ).congr (Eventually.of_forall hpt)
  have hz : (∫ g, j g ∂μ) = 0 := by
    simp_rw [j, ← hpt]
    rw [ℓ.integral_comp_comm hJ, integral_const_mul, (h f).2, mul_zero, map_zero]
  have hjx : 0 < j x := by simpa [j, hbx] using hpos
  have hcont : ContinuousAt j x := hb.continuousAt.mul hℓA
  have hjnonneg (g : G₁) : 0 ≤ j g := by
    by_cases hbg : b g = 0
    · simp [j, hbg]
    · exact mul_nonneg (hnonneg g) (hB (subset_tsupport _ hbg)).le
  have hjpos : 0 < ∫ g, j g ∂μ :=
    (integral_pos_iff_support_of_nonneg hjnonneg hj).2
      (measure_pos_of_mem_nhds μ (hcont.eventually_ne hjx.ne'))
  exact (ne_of_gt hjpos) hz

/-- The pointwise value of a regular character function is determined by
its operator trace and its central covariance. -/
def HarrisRegularCharacterLocalizationStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  ∀ (_hirr : IsIrreducibleCoefficient D ρ) {χ : Subgroup.center G →* ℂˣ}
    (_hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (μ : Measure G₁) [IsHaarMeasure μ] (P : RealRepresentation.{u,v,w,h} D C)
    {Θ Ψ : G → ℂ}, P.IsRegularCharacterFunction μ χ Θ →
      P.IsRegularCharacterFunction μ χ Ψ → EqOn Θ Ψ {γ | IsRegularSemisimple D C γ}

theorem harrisRegularCharacterLocalization :
    HarrisRegularCharacterLocalizationStatement.{u,v,w,a,h} D C ρ := by
  intro hirr χ hχ μ hμ P Θ Ψ hΘ hΨ
  apply eqOn_of_regularCharacter_test_integrals_eq D C ρ hirr hχ μ hΘ.1 hΨ.1 hΘ.2.1 hΨ.2.1
  intro f
  have hi := (hΘ.2.2 f).1
  have hj := (hΨ.2.2 f).1
  simp_rw [mul_sub]
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, RealRepresentation.hasTrace_unique (hΘ.2.2 f).2 (hΨ.2.2 f).2, sub_self]

end Langlands.Shimura.KottwitzReal
