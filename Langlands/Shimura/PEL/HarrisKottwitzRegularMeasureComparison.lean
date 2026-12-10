import Langlands.Shimura.PEL.HarrisKottwitzRegularAwayCentralizer
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealCentralizer

/-! # Common stable-class measures for the two Harris geometric expressions -/

noncomputable section

open NumberField MeasureTheory
open Langlands.Global Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance] finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n p : ℕ} [Fact p.Prime] (D : CentralSimpleUnitaryData E K A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L K] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀))

local notation "σ" => D.rationalInvolution
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "Gaway" => (σ).PrimeToPoints p

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- At an unramified chart, the regular triple orbital measures and the regular terms of a
geometric family can be chosen by transport from a common family of stable-class
centralizer measures. -/
theorem exists_regularOrbitalMeasureComparison
    (hdiv : D.IsDivision)
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ} (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)
    (μaway : Measure Gaway) [μaway.IsHaarMeasure] [μaway.IsMulRightInvariant]
    {μH : Measure (QuotientPoints σ)} [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {fInf : (σ).Points ℝ → ℂ} {φ : (σ).FiniteAdelicPoints → ℂ}
    (Γ : GeometricSide σ μH fInf φ) :
    letI := T.extension.localData.topology
    ∀ (μext : Measure T.ExtensionPoints) [μext.IsHaarMeasure] [μext.IsMulRightInvariant],
      let Index := frobeniusRegularEllipticClasses T
      let rep := fun t : Index => tripleRepresentative D C T t.val
      ∃ (M : ∀ a : RegularRationalStableClass D, RegularStableCentralizerMeasures D a p)
        (I : ∀ t : Index, RegularTripleOrbitalData T (rep t) μaway μext)
        (S : GeometricSide σ μH fInf φ),
        (∀ t : Index, ∃ a : RegularRationalStableClass D,
          (σ).IsGeometricallyConjugate a.representative.val (rep t).rational ∧
          ∃ e : RegularCentralizerTransport D (M a).reference (rep t).rational,
            (M a).finite.atP.map (e.pointsContinuousEquiv (BaseField p)) = (I t).finite.atP ∧
            (M a).finite.away.map (e.pointsContinuousEquiv (PrimeToFiniteAdeles p)) =
              (I t).finite.away) ∧
        (∀ i, IsRegularRational D (S.rep i) →
          ∃ a : RegularRationalStableClass D,
            (σ).IsGeometricallyConjugate a.representative.val (S.rep i) ∧
            ∃ e : RegularCentralizerTransport D (M a).reference (S.rep i),
              S.centralizerMeasure i =
                (sliceProductMeasure (τ (M a).reference) (M a).real (M a).finite.product).map
                  e.adelicEquiv) := by
  classical
  let := T.extension.localData.topology
  intro μext _ _
  dsimp only
  have hcompact (γ : (σ).similitudes) (hr : IsRegularRational D γ) (he : IsElliptic D γ) :=
    compactSpace_realSlice_of_isRegularElliptic D C γ hr he
  have hM (a : RegularRationalStableClass D) :=
    exists_regularStableCentralizerMeasures D C hdiv p a
      (hcompact a.representative.val a.representative.property)
  choose M _ hMp hMaway using hM
  obtain ⟨I, hI⟩ := exists_regularTripleOrbitalFamily C T hdiv hcompact
    (fun t hr hm => hasRegularAwayCentralizerEquiv t hdiv hr hm)
    M (fun a => ⟨hMp a, hMaway a⟩) μaway μext
  obtain ⟨S, hS⟩ := exists_geometricSide_of_regularCentralizerMeasures D C hdiv M Γ
  exact ⟨M, I, S, hI, hS⟩

end Langlands.Shimura.KottwitzGlobal
