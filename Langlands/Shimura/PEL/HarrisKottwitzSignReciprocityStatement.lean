import Langlands.GroupScheme.Adjoint.Quotient
import Langlands.GroupScheme.Adjoint.RelativeQuotient
import Langlands.Shimura.PEL.HarrisKottwitzFiniteStableOrbital
import Langlands.Shimura.PEL.HarrisKottwitzPointCountTerms
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeCentralizerAlgebra
import Langlands.Shimura.Unitary.KottwitzSignReciprocityStatement

/-! # Sign reciprocity for the Harris centralizers -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open Langlands.Global Langlands.GroupScheme
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped Langlands.Shimura.KottwitzLocal

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {p : ℕ} [Fact p.Prime] {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- The global inner form of the rational centralizer that realizes the ordinary
away centralizers, the twisted centralizer, and the compact adjoint real form. -/
def TripleOrbitalData.HasGlobalCompactInnerForm
    {t : KottwitzTriple D p T.extension.field.Carrier}
    {μaway : Measure (D.rationalInvolution.PrimeToPoints p)}
    {μp : letI := T.extension.localData.topology; Measure T.ExtensionPoints}
    (M : TripleOrbitalData T t μaway μp) : Prop :=
  letI := T.extensionAlgebra
  letI := T.extensionScalarTower
  let I₀ := (rationalCentralizer D t.rational).group
  ∃ (I I₀ad : GroupScheme (Spec (CommRingCat.of ℚ))) (q₀ : I₀ ⟶ I₀ad)
    (hq₀ : IsRelativeAdjointQuotient q₀),
    hq₀.innerAction.IsEtaleInnerForm I ∧
    (∀ v : PrimeToFinitePlace p, Nonempty (baseChangeField I (FiniteCompletion ℚ v.1) ≅
      awayCentralizerModel D t.away v)) ∧
    Nonempty (baseChangeField I (BaseField p) ≅ M.atPModel.group) ∧
    ∃ (Iad : GroupScheme (Spec (CommRingCat.of ℝ))) (q : baseChangeField I ℝ ⟶ Iad),
      IsAdjointQuotient q ∧ splitRank Iad = 0

/-- The signs of a triple with a global compact inner form have product one. -/
def HarrisKottwitzPointCountSignStatement : Prop :=
  ∀ (_hD : D.IsDivision) (t : KottwitzTriple D p T.extension.field.Carrier),
    IsElliptic D t.rational →
    ∀ (μaway : Measure (D.rationalInvolution.PrimeToPoints p))
      (μp : letI := T.extension.localData.topology; Measure T.ExtensionPoints)
      (M : TripleOrbitalData T t μaway μp),
      M.HasGlobalCompactInnerForm D C T → M.sign = 1

end Langlands.Shimura.PEL.KottwitzPointCount

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ

/-- At the diagonal rational point, the product of the finite signs and the
actual real sign of a semisimple centralizer is one. -/
def HarrisKottwitzRationalCentralizerSignStatement : Prop :=
  have := ‹IsScalarTower ℚ K A›;
  ∀ (hD : D.IsDivision) (γ : (σ).similitudes),
    KottwitzReal.IsSemisimple D C ((σ).diagonalPoints ℝ γ) →
    letI := D.similitudeSubfieldField γ hD
    letI : Module.Finite K A := D.finite
    letI : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
    ∀ (μf : Measure Gf)
      (M : FiniteOrbitalMeasures D (D.similitudeSubfieldFixed γ hD) (D.similitudeSubfield γ)
        μf (AlgebraInvolution.finiteAdelicDiagonal σ γ)),
      M.sign * KottwitzReal.centralizerSign D C ((σ).diagonalPoints ℝ γ) = 1

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.PEL

/-- Unitary sign reciprocity and its two applications to the Harris trace formula. -/
def HarrisKottwitzSignReciprocityStatement : Prop :=
  FiniteUnitary.UnitaryKottwitzSignProductFormulaStatement.{u} ∧
    (∀ (E K A : Type) [Field E] [NumberField E] [IsTotallyReal E]
      [Field K] [NumberField K] [IsTotallyComplex K]
      [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
      [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
      [Module.Finite ℚ A] (n : ℕ) (D : CentralSimpleUnitaryData E K A n)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ),
      KottwitzGlobal.HarrisKottwitzRationalCentralizerSignStatement D C ∧
      ∀ (p : ℕ) [Fact p.Prime] (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
        (θ : ℂ →+* PadicAlgCl p) (j : ℕ) (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j),
        KottwitzPointCount.HarrisKottwitzPointCountSignStatement D C T)

end Langlands.Shimura.PEL
