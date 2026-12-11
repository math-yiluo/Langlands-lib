import Langlands.Shimura.PEL.HarrisKottwitzFiniteStableOrbital
import Langlands.Shimura.PEL.HarrisKottwitzGeometricConjugateTransporter
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration

/-! # Kottwitz's Lemma 4.1 for Harris division algebras -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open MeasureTheory NumberField
open scoped Classical ENNReal NNReal Langlands.Shimura.KottwitzLocal

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal Langlands.TraceFormula

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σD" => D.rationalInvolution
local notation "Gℝ" => AlgebraInvolution.Points σD ℝ
local notation "G₁" => ↥(normOne σD)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σD

/-- The semisimple rational similitudes modulo geometric conjugacy. The real
matrix charts read semisimplicity after passage to the algebraic closure. -/
def RationalSemisimpleStableClass : Type :=
  Quotient (α := {γ : AlgebraInvolution.similitudes σD // IsSemisimple D C (AlgebraInvolution.diagonalPoints σD ℝ γ)})
    { r := fun γ δ => AlgebraInvolution.IsGeometricallyConjugate σD γ.1 δ.1
      iseqv := ⟨fun _ => IsConj.refl _, fun h => h.symm, fun h k => h.trans k⟩ }

/-- A rational representative of the semisimple stable class. -/
def RationalSemisimpleStableClass.representative (s : RationalSemisimpleStableClass D C) :
    {γ : AlgebraInvolution.similitudes σD // IsSemisimple D C (AlgebraInvolution.diagonalPoints σD ℝ γ)} :=
  Quotient.out s

variable [Module.Finite ℚ A]

/-- The Tamagawa Haar measure on the adelic group with its real split component
removed, specified by the real trace density and the finite Tamagawa product.
The positive scale compares this measure with the ambient Haar of the geometric side. -/
structure HarrisTamagawaHaar (μ₁ : Measure G₁) (μH : Measure (QuotientPoints σD)) where
  real : OrbitalMeasures D C μ₁ (1 : Gℝ) 1
  finite : FiniteCentralizerMeasure D E F (1 : Gf)
  scale : ℝ≥0
  scale_pos : 0 < scale
  rectangle : ∀ (B : Set G₁) (U : Set Gf), MeasurableSet B → MeasurableSet U →
    (scale • μH) (B ×ˢ U) = real.centralizer (Subtype.val ⁻¹' B) *
      finite.measure (Subtype.val ⁻¹' U)
  covolume : TamagawaCovolume (rationalSubgroup σD) (scale • μH)

/-- The finite ambient Haar measure for the orbital integrals, giving the level volume one. -/
def HarrisTamagawaHaar.finiteHaar {μ₁ : Measure G₁} {μH : Measure (QuotientPoints σD)}
    (T : HarrisTamagawaHaar D C μ₁ μH) (K : CompactOpenLevel Gf) : Measure Gf :=
  let μf := Measure.map Subtype.val T.finite.measure
  (μf (K.subgroup : Set Gf))⁻¹ • μf

section StableOrbitalIntegral

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable (hD : D.IsDivision) (γ : D.rationalInvolution.similitudes)

local notation "L" => D.similitudeSubfield γ
local notation "L₀" => D.similitudeSubfieldFixed γ hD

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem centralizerNumberField :
    letI := D.similitudeSubfieldField γ hD
    NumberField L := by
  let := D.similitudeSubfieldField γ hD
  let : Module.Finite F A := D.finite
  exact NumberField.of_module_finite F L

/-- Centralizer measures on the real and finite parts of the adelic stable class.
The finite factors use the centre and involution fixed field of the rational centralizer. -/
structure HarrisStableClassMeasures (μ₁ : Measure G₁) (μf : Measure Gf) (φ : Gf → ℂ) where
  real : StableClassMeasures D C μ₁ (AlgebraInvolution.diagonalPoints σD ℝ γ)
  finite :
    letI := D.similitudeSubfieldField γ hD
    letI := centralizerNumberField D hD γ
    FiniteStableClassMeasures D L₀ L μf (AlgebraInvolution.finiteAdelicDiagonal σD γ) φ

/-- The stable orbital integral for the level-volume-one ambient finite Haar.
The real density scale converts the real orbital measures to density-one
centralizer measures before taking the product with the finite integral. -/
def harrisStableOrbitalIntegral {μ₁ : Measure G₁} {μf : Measure Gf} {φ : Gf → ℂ}
    (M : HarrisStableClassMeasures D C hD γ μ₁ μf φ) (fInf : Gℝ → ℂ) : ℂ :=
  letI := D.similitudeSubfieldField γ hD
  letI := centralizerNumberField D hD γ
  (M.real.densityScale : ℂ) * KottwitzReal.stableOrbitalIntegral D C M.real fInf *
    finiteStableOrbitalIntegral D L₀ L M.finite

end StableOrbitalIntegral

omit [Module.Finite ℚ A] in
/-- Kottwitz's Lemma 4.1 for Harris division algebras. The geometric side equals
`τ(G)` times the sum over rational semisimple stable conjugacy classes, with
the orbital integrals using the ambient Haar of the geometric side. -/
def HarrisKottwitzLemma41Statement : Prop :=
  have := ‹Module.Finite ℚ A›;
  have := ‹IsScalarTower ℚ F A›;
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (hD : D.IsDivision) (K : CompactOpenLevel Gf) (μ₁ : Measure G₁)
      (μH : Measure (QuotientPoints σD)),
    IsProductHaar σD μ₁ K.subgroup μH →
    ∀ (χ : Subgroup.center Gℝ →* ℂˣ) (fInf : TestFunction σD χ) (φ : Gf → ℂ),
      IsLocallyConstant φ → HasCompactSupport φ →
      ∀ Γ : GeometricSide σD μH fInf.toFun φ,
        ∃ T : HarrisTamagawaHaar D C μ₁ μH,
          let Measures := ∀ s : RationalSemisimpleStableClass D C,
            HarrisStableClassMeasures D C hD s.representative.val μ₁
              (HarrisTamagawaHaar.finiteHaar D C T K) φ
          Nonempty Measures ∧
          ∀ M : Measures,
            let SO := fun s : RationalSemisimpleStableClass D C =>
              harrisStableOrbitalIntegral D C hD s.representative.val (M s) fInf.toFun
            (Function.support SO).Finite ∧
              Γ.value = (tamagawaNumber (rationalSubgroup σD) T.covolume : ℂ) * ∑ᶠ s, SO s

end Langlands.Shimura.KottwitzGlobal
