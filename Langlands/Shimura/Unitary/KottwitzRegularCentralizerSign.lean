import Langlands.Shimura.PEL.HarrisKottwitzPointCountTerms
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Langlands.Shimura.Unitary.KottwitzSplitChartMatchingReduction

/-! # Kottwitz signs for regular centralizers -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- The sign of an inner form of a commutative quasi-split centralizer is one.
At regular elements both local matching sums have unit weights, as do
the away centralizer signs of a regular triple. -/
def CommutativeCentralizerSignStatement : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (Q : QuasiSplitCentralizer p) [IsCommMonObj Q.group.X]
      (I : GroupScheme (Spec (CommRingCat.of (BaseField p))))
      (inner : Q.action.IsEtaleInnerForm I),
    centralizerSign Q I inner = 1) ∧
  (∀ {E : Type u} {K : Type v} {A : Type w}
      [Field E] [NumberField E] [IsTotallyReal E]
      [Field K] [NumberField K] [IsTotallyComplex K]
      [Algebra E K] [Algebra.IsQuadraticExtension E K]
      [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
      [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
      {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
      {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
      {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
      {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {T : TestDatum.{u, v, w, uU} c θ nfun j}
      (B : SphericalBaseChange hΦ T) (gamma : LocalPoints σ (rationalPrimePlace p)),
    IsRegularSemisimple T.geometric gamma →
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    letI := T.extensionAlgebra
    letI := T.extensionScalarTower
    let G := LocalPoints σ (rationalPrimePlace p)
    let idG := MonoidHom.id G
    let X : Set G := {x | IsStablyConjugate gamma x}
    let Y : Set T.ExtensionPoints := {x | T.IsNormOf gamma x}
    ∀ (rF : ConjugacyRepresentatives idG X) (rU : ConjugacyRepresentatives T.twist Y)
      (mF : Measure G) (mU : Measure T.ExtensionPoints)
      (oF : RegularOrbitalMeasures idG mF X) (oU : RegularOrbitalMeasures T.twist mU Y)
      (Q : QuasiSplitCentralizer p)
      (IF : ∀ i, CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) (rF.rep i : G))
      (IU : ∀ i, CentralizerModel (p := p) T.extensionFrobenius (rU.rep i : T.ExtensionPoints))
      (innerF : ∀ i, Q.action.IsEtaleInnerForm (IF i).group)
      (innerU : ∀ i, Q.action.IsEtaleInnerForm (IU i).group),
    let f := complexHeckeFunction B.fj
    let phi := complexHeckeFunction T.phi
    rF.signedOrbitalIntegral oF (fun i => centralizerSign Q (IF i).group (innerF i)) f =
      rF.signedOrbitalIntegral oF (fun _ => 1) f ∧
    rU.signedOrbitalIntegral oU (fun i => centralizerSign Q (IU i).group (innerU i)) phi =
      rU.signedOrbitalIntegral oU (fun _ => 1) phi) ∧
  (∀ {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
      [Field K] [NumberField K] [IsTotallyComplex K]
      [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
      [Algebra E A] [Algebra K A] [IsScalarTower E K A]
      [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
      {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
      {p : ℕ} [Fact p.Prime] {M : Type uU} [Field M] [Algebra ℚ M]
      (t : KottwitzTriple D p M),
    IsRegularRational D t.rational → t.HasMatchingAwayComponents →
    ∀ (v : PrimeToFinitePlace p) (Q : FiniteCentralizerSignData (awayCentralizerModel D t.away v)),
      Q.sign = 1)

end Langlands.Shimura.KottwitzLocal
