import Langlands.Representation.RealReductive.Bridge.HarrisSimilitude
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert

/-!
# Admissibility for the Cartan fixed subgroup of the Harris similitude group

With a positive scalar character, admissibility on the Harris stabilizer
implies admissibility on the Cartan fixed subgroup.
-/

noncomputable section

open scoped InnerProductSpace Matrix
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "K" => RealReductiveGroup.maximalCompact (harrisSimilitude D C)
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₁" => normOneCompactStabilizer D C
local notation "L" => harrisSimilitudeNormOneCompact D C

omit [IsScalarTower E F A] in
private theorem continuous_positiveScalarValue (π : HilbertRepresentation.{w,h} G)
    [Nontrivial π.Space] {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : π.Space),
      π.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x) :
    Continuous fun r : positiveRealScalars => (ψ r : ℂ) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
  have hact : Continuous fun r : positiveRealScalars => π.action (scalarPoint σ r.val) x :=
    π.continuous_action.comp
      (((continuous_scalarPoint σ).comp continuous_subtype_val).prodMk continuous_const)
  have hc : Continuous fun r : positiveRealScalars =>
      ⟪x, π.action (scalarPoint σ r.val) x⟫_ℂ / ⟪x, x⟫_ℂ :=
    (continuous_const.inner hact).div_const _
  refine hc.congr fun r => ?_
  rw [hψ, inner_smul_right, mul_div_assoc, div_self hxx, mul_one]

/-- Admissibility for the Harris stabilizer descends to its compact factor by
twisting each compact type with the positive scalar character. -/
private theorem isAdmissible_normOne_of_positiveScalarCharacter
    (π : HilbertRepresentation.{w,h} G) {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : π.Space),
      π.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x)
    (hadm : Archimedean.IsAdmissible π.action K∞) :
    Archimedean.IsAdmissible (π.action.comp (G₁).subtype) K₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  intro d τ hτ
  by_cases hn : Nontrivial π.Space
  · let τ' : K∞ →* Matrix (Fin d) (Fin d) ℂ :=
      { toFun := fun k => (ψ (harrisCompactScalar D C k) : ℂ) • τ (normOneCompactProjection D C k)
        map_one' := by simp
        map_mul' := fun _ _ => by simp only [_root_.map_mul, Units.val_mul, smul_mul_smul_comm] }
    have hproj : Continuous (normOneCompactProjection D C) :=
      continuous_induced_rng.mpr ((continuous_normOneProjection σ).comp continuous_subtype_val)
    have hτ' : Continuous τ' :=
      ((continuous_positiveScalarValue D π hψ).comp
        (continuous_harrisCompactScalar D C)).smul (hτ.comp hproj)
    have := hadm d τ' hτ'
    apply Submodule.finiteDimensional_of_le (S₂ := intertwiners π.action K∞ d τ')
    intro T hT k x
    change T (((ψ (harrisCompactScalar D C k) : ℂ) •
      τ (normOneCompactProjection D C k)) *ᵥ x) = π.action k.val (T x)
    rw [Matrix.smul_mulVec, map_smul, hT]
    change (ψ (harrisCompactScalar D C k) : ℂ) • π.action (normalized σ k.val).val (T x) =
      π.action k.val (T x)
    rw [← hψ, harrisCompactScalar_val]
    conv_rhs => rw [← scalarPoint_mul_normalized σ k.val, map_mul]
    rfl
  · let : Subsingleton π.Space := not_nontrivial_iff_subsingleton.mp hn
    infer_instance

/-- With a positive scalar character, admissibility on the Harris stabilizer
implies admissibility on the Cartan fixed subgroup. -/
theorem isAdmissible_harrisSimilitude_of_harrisStabilizer
    (π : HilbertRepresentation.{w,h} G) {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : π.Space),
      π.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x)
    (hadm : Archimedean.IsAdmissible π.action K∞) :
    letI : Module.Finite ℚ A := D.finite_rat
    Archimedean.IsAdmissible π.action K := by
  let : Module.Finite ℚ A := D.finite_rat
  let π₁ := π.action.comp (G₁).subtype
  have hL : Archimedean.IsAdmissible π₁ L :=
    (isAdmissible_iff_of_normOneCompactStabilizer_le D C π₁ L
      (isCompact_harrisSimilitude_cartanOnNormOne D C)
      (normOneCompactStabilizer_le_harrisSimilitude_cartanOnNormOne D C)).mpr
        (isAdmissible_normOne_of_positiveScalarCharacter D C π hψ hadm)
  intro d τ hτ
  let e := harrisSimilitudeNormOneCompactEquiv D C
  let τL := τ.comp e.toMonoidHom
  have := hL d τL (hτ.comp e.continuous)
  apply Submodule.finiteDimensional_of_le (S₂ := intertwiners π₁ L d τL)
  intro T hT k x
  exact hT (e k) x

/-- The admissibility transfer with the character given on the split component. -/
theorem isAdmissible_harrisSimilitude_of_splitCharacter
    (π : HilbertRepresentation.{w,h} G) :
    letI : Module.Finite ℚ A := D.finite_rat
    (∃ chi : (harrisSimilitude D C).splitComponent →* ℂˣ,
      ∀ (a : (harrisSimilitude D C).splitComponent) (x : π.Space),
        π.action a x = (chi a : ℂ) • x) →
      Archimedean.IsAdmissible π.action K∞ → Archimedean.IsAdmissible π.action K := by
  let : Module.Finite ℚ A := D.finite_rat
  rintro ⟨chi, hchi⟩ hadm
  let f : positiveRealScalars →* (harrisSimilitude D C).splitComponent :=
    ((scalarPoint σ).comp positiveRealScalars.subtype).codRestrict _ fun r =>
      (mem_harrisSimilitude_splitComponent D C).mpr ⟨r, rfl⟩
  exact isAdmissible_harrisSimilitude_of_harrisStabilizer D C π
    (ψ := chi.comp f) (fun r x => hchi (f r) x) hadm

end Langlands.RealReductive.Bridge
