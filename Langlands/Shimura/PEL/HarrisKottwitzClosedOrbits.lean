import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalIntegrability
import Langlands.Shimura.Unitary.ClosedUnitaryOrbit
import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm

/-! # Closed semisimple orbits on the Harris norm-one section -/

noncomputable section

open NumberField Algebra Set Topology MeasureTheory
open Langlands.TraceFormula
open scoped TensorProduct Classical Matrix.Norms.Operator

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
local notation "ν" => ((multiplier σ).comp (normOne σ).subtype)

private def matrixUnit : G₁ →* Mˣ :=
  (MonoidHom.fst Mˣ ℝˣ).comp
    (MulEquiv.prodUnits.toMonoidHom.comp ((realPointMatrixUnit D C).comp (normOne σ).subtype))

private theorem continuous_matrixUnit : Continuous (matrixUnit D C) :=
  continuous_fst.comp (Homeomorph.prodUnits.continuous.comp
    ((isClosedEmbedding_realPointMatrixUnit D C).continuous.comp continuous_subtype_val))

private theorem matrixUnit_injective : Function.Injective (matrixUnit D C) :=
  fun _ _ h => Subtype.ext (pointMatrices_injective D C (congrArg Units.val h))

private theorem matrixUnit_similitude (x : G₁) :
    matrixUnit D C x * (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).units (matrixUnit D C x) = AlgebraInvolution.scalarUnits (ν x) :=
  Units.ext (pointMatrices_similitude D C x.val)

private theorem exists_unitary_lift (k : (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary) :
    ∃ x : G₁, ν x = 1 ∧ matrixUnit D C x = k.val := by
  let e := D.realMatrixEquiv C
  let a : Bˣ := Units.map e.symm.toMonoidHom k.val
  have ha : e (a : B) = k.val.val := e.apply_symm_apply _
  let v : (AlgebraInvolution.baseChange σ ℝ).unitary := ⟨a, by
    apply ((AlgebraInvolution.baseChange σ ℝ).mem_unitary_iff a).mpr
    apply e.injective
    rw [map_mul, D.realMatrixEquiv_involution C, ha, map_one]
    exact ((harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).mem_unitary_iff k.val).mp k.property⟩
  let x : G₁ := ⟨(AlgebraInvolution.baseChange σ ℝ).unitaryInclusion v, by change (1 : ℝˣ) ^ 2 = 1; simp⟩
  exact ⟨x, rfl, Units.ext ha⟩

private def multiplierOneOrbit (x : G₁) : Set G₁ :=
  {y | ∃ k : G₁, ν k = 1 ∧ k * x = y * k}

private theorem isClosed_multiplierOneOrbit (x : G₁) (hx : IsSemisimple D C x.val) :
    IsClosed (multiplierOneOrbit D x) := by
  let S := {y : G₁ | ν y = ν x}
  have hν : Continuous (ν : G₁ → ℝˣ) :=
    (AlgebraInvolution.Points.continuous_multiplier σ ℝ).comp continuous_subtype_val
  have hS : IsClosed S := isClosed_eq hν continuous_const
  let j : S → (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).SimilitudeLevel (ν x) := fun y => ⟨matrixUnit D C y.val, by
    rw [matrixUnit_similitude, y.property]⟩
  let X : (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).SimilitudeLevel (ν x) := ⟨matrixUnit D C x, matrixUnit_similitude D C x⟩
  obtain ⟨p, hp, hpx⟩ := exists_separable_aeval_of_semisimple_matrix_family
    (pointMatrices D C x.val) hx
  have hj : Continuous j := ((continuous_matrixUnit D C).comp continuous_subtype_val).subtype_mk _
  let O := {y : (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).SimilitudeLevel (ν x) | ∃ k : (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary, k.val * X.val = y.val * k.val}
  have hO : IsClosed O :=
    (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).isClosed_unitaryOrbit_of_separable_complex
      (ν x) X hp hpx
  suffices he : Subtype.val '' (j ⁻¹' O) = multiplierOneOrbit D x by
    rw [← he]
    exact hS.isClosedMap_subtype_val _ (hO.preimage hj)
  ext y
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨k, hk⟩, rfl⟩
    obtain ⟨a, ha, haq⟩ := exists_unitary_lift D C k
    refine ⟨a, ha, matrixUnit_injective D C ?_⟩
    simpa only [map_mul, haq] using hk
  · rintro ⟨k, hk, hxy⟩
    have hy : y ∈ S := by
      have h := congrArg ν hxy
      rw [map_mul, map_mul, hk, one_mul, mul_one] at h
      exact h.symm
    have hku : matrixUnit D C k ∈ (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary := by
      apply ((harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).mem_unitary_iff _).mpr
      have h := pointMatrices_similitude D C k.val
      rw [show multiplier σ k.val = 1 from hk, Units.val_one, map_one] at h
      exact h
    exact ⟨⟨y, hy⟩, ⟨⟨matrixUnit D C k, hku⟩, by
      simpa only [map_mul] using congrArg (matrixUnit D C) hxy⟩, rfl⟩

private theorem eq_one_or_eq_neg_one (x : G₁) : ν x = 1 ∨ ν x = -1 := by
  have hs : ((ν x : ℝˣ) : ℝ) ^ 2 = 1 := by
    have h : (multiplier σ x.val) ^ 2 = 1 := x.property
    have h' := congrArg (fun r : ℝˣ => (r : ℝ)) h
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h'
    exact h'
  rcases sq_eq_one_iff.mp hs with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

private theorem isClosed_normOneOrbit (x : G₁) (hx : IsSemisimple D C x.val) :
    IsClosed (Set.range fun g : G₁ => g⁻¹ * x * g) := by
  classical
  by_cases hn : ∃ a : G₁, ν a = -1
  · obtain ⟨a, ha⟩ := hn
    let z := a * x * a⁻¹
    have hz : IsSemisimple D C z.val := by
      apply isSemisimple_of_isStablyConjugate D C _ hx
      exact (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)).map_isConj
        (isConj_iff.mpr ⟨a.val, rfl⟩)
    have he : Set.range (fun g : G₁ => g⁻¹ * x * g) =
        multiplierOneOrbit D x ∪ multiplierOneOrbit D z := by
      ext y
      constructor
      · rintro ⟨g, rfl⟩
        rcases eq_one_or_eq_neg_one D g with hg | hg
        · exact Or.inl ⟨g⁻¹, by simp only [map_inv, hg, inv_one], by group⟩
        · refine Or.inr ⟨g⁻¹ * a⁻¹, ?_, ?_⟩
          · simp only [map_mul, map_inv, hg, ha, inv_neg, inv_one, neg_mul_neg, one_mul]
          · change g⁻¹ * a⁻¹ * (a * x * a⁻¹) = g⁻¹ * x * g * (g⁻¹ * a⁻¹)
            group
      · rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩)
        · exact ⟨k⁻¹, by
          show k⁻¹⁻¹ * x * k⁻¹ = y
          rw [inv_inv, hk, mul_assoc, mul_inv_cancel, mul_one]⟩
        · refine ⟨(k * a)⁻¹, ?_⟩
          have he : k * z * k⁻¹ = y := mul_inv_eq_iff_eq_mul.mpr hk
          calc
            _ = k * z * k⁻¹ := by simp only [inv_inv, z, mul_inv_rev, mul_assoc]
            _ = _ := he
    rw [he]
    exact (isClosed_multiplierOneOrbit D C x hx).union (isClosed_multiplierOneOrbit D C z hz)
  · have he : Set.range (fun g : G₁ => g⁻¹ * x * g) = multiplierOneOrbit D x := by
      ext y
      constructor
      · rintro ⟨g, rfl⟩
        have hg := (eq_one_or_eq_neg_one D g).resolve_right (fun h => hn ⟨g, h⟩)
        exact ⟨g⁻¹, by simp only [map_inv, hg, inv_one], by group⟩
      · rintro ⟨k, _, hk⟩
        exact ⟨k⁻¹, by
          show k⁻¹⁻¹ * x * k⁻¹ = y
          rw [inv_inv, hk, mul_assoc, mul_inv_cancel, mul_one]⟩
    rw [he]
    exact isClosed_multiplierOneOrbit D C x hx

/-- Every semisimple real point has a closed orbit on the norm-one
section after positive scalar normalization. -/
theorem isClosed_normalizedOrbit (γ : G) (hγ : IsSemisimple D C γ) :
    IsClosed (Set.range fun g : G₁ => g⁻¹ * normalized σ γ * g) := by
  apply isClosed_normOneOrbit D C
  intro τ
  rw [pointMatrices_normalized, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  exact Module.End.IsSemisimple_smul _ (hγ τ)

variable [Module.Finite ℚ A]

/-- Every Harris test function is integrable on each semisimple
representative for any of the compatible quotient measures. -/
theorem integrable_orbitalTest_of_isSemisimple
    {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ)
    {μ : Measure G₁} {c : ℝ} (γ : G) (hγ : IsSemisimple D C γ)
    (O : OrbitalMeasures D C μ γ c) :
    Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
      (orbitalTest D γ f.toFun)) O.quotient :=
  integrable_orbitalTest_of_isClosed_orbit D C f γ O (isClosed_normalizedOrbit D C γ hγ)

omit [Module.Finite ℚ A] in
/-- Normalized semisimple orbits are closed, and every Harris test is
integrable on them for every compatible quotient measure. -/
def HarrisKottwitzClosedOrbitsStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ γ : G, IsSemisimple D C γ →
    IsClosed (Set.range fun g : G₁ => g⁻¹ * normalized σ γ * g) ∧
    ∀ (χ : Subgroup.center G →* ℂˣ) (f : TestFunction σ χ) (μ : Measure G₁) (c : ℝ)
      (O : OrbitalMeasures D C μ γ c),
      Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
        (orbitalTest D γ f.toFun)) O.quotient

omit [Module.Finite ℚ A] in
theorem harrisKottwitzClosedOrbits : HarrisKottwitzClosedOrbitsStatement D C := by
  letI : Module.Finite ℚ A := D.finite_rat
  intro γ hγ
  exact ⟨isClosed_normalizedOrbit D C γ hγ, fun _ f _ _ O =>
    integrable_orbitalTest_of_isSemisimple D C f γ hγ O⟩

end Langlands.Shimura.KottwitzReal
