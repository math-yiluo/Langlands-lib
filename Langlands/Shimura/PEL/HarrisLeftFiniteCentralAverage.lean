import Langlands.Shimura.PEL.HarrisCentralAverage
import Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs

/-! # Central averaging preserves left finiteness of Harris tests -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.FunctionAction Langlands.FiniteVectors
open scoped InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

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
local notation "K∞" => D.archimedeanCentralizer C
local notation "Λ" => functionRepresentation K∞ G
local notation "Zs" => (Subgroup.center G ⊓ normOne σ : Subgroup G)
local notation "Z₁" => ↥Zs

/-- The inverse central character of a nonzero continuous Hilbert representation is
continuous, as seen by evaluating its action on one nonzero vector. -/
theorem RealRepresentation.continuous_centralCharacter
    {χ : Subgroup.center G →* ℂˣ} (P : RealRepresentation.{u,v,w,h} D C)
    (hP : HasCentralCharacter σ P.linearAction χ⁻¹) : Continuous χ := by
  let : Nontrivial P.Space := P.irreducible.1
  obtain ⟨v, hv⟩ := exists_ne (0 : P.Space)
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  have haction : Continuous fun z : Subgroup.center G => P.action z.val v :=
    P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hinv : Continuous fun z : Subgroup.center G => (((χ z)⁻¹ : ℂˣ) : ℂ) := by
    refine (((continuous_const (y := v)).inner haction).div_const ⟪v, v⟫_ℂ).congr fun z => ?_
    have he : P.action z.val v = (((χ z)⁻¹ : ℂˣ) : ℂ) • v := hP z v
    rw [he, inner_smul_right, mul_div_cancel_right₀ _ hvv]
  rw [Units.continuous_iff]
  refine ⟨?_, hinv⟩
  convert hinv.inv₀ (fun z => ((χ z)⁻¹).ne_zero) using 1
  funext z
  change (χ z : ℂ) = ((((χ z)⁻¹ : ℂˣ) : ℂ))⁻¹
  rw [← Units.val_inv_eq_inv_val, inv_inv]

private theorem isLeftCompactFinite_centralAverage
    [MeasurableSpace Z₁] [BorelSpace Z₁] [CompactSpace Z₁]
    (ν : Measure Z₁) [IsFiniteMeasure ν] (ψ : Z₁ →* ℂˣ) (hψ : Continuous ψ)
    {f : G → ℂ} (hfc : Continuous f) (hf : IsLeftCompactFinite D C f) :
    IsLeftCompactFinite D C (centralAverage Zs ν ψ f) := by
  let : Module.Finite ℚ A := D.finite_rat
  let S := orbitSpan Λ f
  let : FiniteDimensional ℂ S := hf
  have hS (v : G → ℂ) (hv : v ∈ S) : Continuous v := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      exact hfc.comp (continuous_const.mul continuous_id)
    | zero => exact continuous_zero
    | add v w _ _ hv hw => exact hv.add hw
    | smul c v _ hv => exact continuous_const.smul hv
  have hint (v : S) (g : G) : Integrable
      (fun z : Z₁ => (((ψ z)⁻¹ : ℂˣ) : ℂ) * v.val (z.val * g)) ν :=
    ((Units.continuous_val.comp hψ.inv).mul
      ((hS v.val v.property).comp (continuous_subtype_val.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let avg : S →ₗ[ℂ] G → ℂ :=
    { toFun := fun v => centralAverage Zs ν ψ v.val
      map_add' v w := by
        funext g
        simp only [centralAverage, Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add (hint v g) (hint w g)
      map_smul' c v := by
        funext g
        change (∫ z : Z₁, (((ψ z)⁻¹ : ℂˣ) : ℂ) * (c * v.val (z.val * g)) ∂ν) =
          c * ∫ z : Z₁, (((ψ z)⁻¹ : ℂˣ) : ℂ) * v.val (z.val * g) ∂ν
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_left_comm _ _ _) }
  have hle : orbitSpan Λ (centralAverage Zs ν ψ f) ≤ avg.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨Λ k f, action_mem_orbitSpan Λ k f⟩, ?_⟩
    funext g
    change (∫ z : Z₁, (((ψ z)⁻¹ : ℂˣ) : ℂ) * f (k.val⁻¹ * (z.val * g)) ∂ν) =
      ∫ z : Z₁, (((ψ z)⁻¹ : ℂˣ) : ℂ) * f (z.val * (k.val⁻¹ * g)) ∂ν
    apply integral_congr_ae
    filter_upwards with z
    have hz : k.val⁻¹ * z.val = z.val * k.val⁻¹ :=
      (Subgroup.mem_center_iff.mp z.property.1) k.val⁻¹
    rw [← mul_assoc, ← mul_assoc, hz]
  exact Submodule.finiteDimensional_of_le hle

/-- A left-finite test of continuous central character has a left-finite, fully centrally
covariant test with the same integrated operator in every representation of the inverse
central character. -/
def HarrisLeftFiniteCentralAverageStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ), Continuous χ →
  ∀ f : TestFunction σ χ, IsLeftCompactFinite D C f.toFun →
    ∃ f' : TestFunction σ χ, IsCentrallyCovariant D f' ∧ IsLeftCompactFinite D C f'.toFun ∧
      ∀ (μ : Measure G₁) [IsHaarMeasure μ] (P : RealRepresentation.{u,v,w,h} D C),
        HasCentralCharacter σ P.linearAction χ⁻¹ →
          P.integratedTestFunction μ f' = P.integratedTestFunction μ f

theorem harrisLeftFiniteCentralAverage : HarrisLeftFiniteCentralAverageStatement.{u,v,w,h} D C := by
  intro χ hχ f hf
  let : Module.Finite ℚ A := D.finite_rat
  have : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  let : MeasurableSpace Z₁ := borel Z₁
  have : BorelSpace Z₁ := ⟨rfl⟩
  have : CompactSpace Z₁ := compactSpace_centreNormOne D C
  let ν : Measure Z₁ := haarMeasure ⊤
  have : IsHaarMeasure ν := isHaarMeasure_haarMeasure _
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have h := haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Z₁))
    rw [TopologicalSpace.PositiveCompacts.coe_top] at h
    exact h
  let ψ : Z₁ →* ℂˣ := χ.comp (centreNormOneToCentre D)
  have hψ : Continuous ψ := hχ.comp (continuous_subtype_val.subtype_mk _)
  have hZ : Continuous fun z : Z₁ => z.val := continuous_subtype_val
  let avg := centralAverage Zs ν ψ f.toFun
  have hequiv (r : positiveRealScalars) (g : G) :
      avg (scalarPoint σ r.val * g) = (χ (scalarCentral σ r.val) : ℂ) * avg g :=
    centralAverage_mul_of_mem_center inf_le_left ν ψ (f.equivariant r) g
  let f' : TestFunction σ χ :=
    { toFun := avg
      smooth := isSmoothReal_centralIntegral inf_le_left hZ ν
        (Units.continuous_val.comp hψ.inv) f.smooth
      compact := hasCompactSupport_centralAverage_normOne inf_le_right hZ ν ψ f.compact
      equivariant := hequiv }
  refine ⟨f', ?_, isLeftCompactFinite_centralAverage D C ν ψ hψ
    (continuous_of_isSmoothReal σ f.smooth) hf, ?_⟩
  · intro z g
    let r := scale σ z.val
    let z₁ : Z₁ := ⟨(normalized σ z.val).val, ⟨Subgroup.mul_mem _
      (Subgroup.inv_mem _ (scalarCentral σ r).property) z.property, (normalized σ z.val).property⟩⟩
    have hz : scalarPoint σ r * z₁.val = z.val := scalarPoint_mul_normalized σ z.val
    have hχz : χ z = χ (scalarCentral σ r) * ψ z₁ := by
      change χ z = χ (scalarCentral σ r) * χ (centreNormOneToCentre D z₁)
      rw [← map_mul]
      congr 1
      exact Subtype.ext hz.symm
    have hself : avg (z₁.val * g) = (ψ z₁ : ℂ) * avg g :=
      centralAverage_mul_self inf_le_left ν ψ f.toFun z₁ g
    change avg (z.val * g) = (χ z : ℂ) * avg g
    rw [← hz, mul_assoc, hequiv ⟨r, scale_mem_positiveRealScalars σ _⟩, hself, hχz,
      Units.val_mul, mul_assoc]
  · intro μ hμ P hP
    let : SigmaCompactSpace G₁ := by
      have : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
      have : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
      infer_instance
    exact ContinuousLinearMap.ext fun x => integral_centralAverage_smul_action ν f μ P hP x

end Langlands.Shimura.KottwitzReal
