import Langlands.Shimura.Unitary.KottwitzSplitChartMatchingReduction

/-! # Witnesses for regular orbital matching at split charts -/

open NumberField MeasureTheory

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- At a regular semisimple point of a split chart, the ordinary stable class and the norm
fibre have finite sets of conjugacy representatives. For any supplied volume-one ambient
bi-invariant Haar measures, both fibres admit orbital measure profiles and centralizer
models that are étale inner forms of one quasi-split model. The centralizer Haar
measures in both profiles are associated with one tangent volume. -/
def SplitChartRegularOrbitalWitnessStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime],
    IsSplitAbovePrime E K p →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (nfun : (K →+* ℂ) → ℕ) (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j)
      (gamma : LocalPoints σ (rationalPrimePlace p)),
      letI := D.extension.localData.topology
      letI := D.extension.localData.valuativeRel
      letI := D.extension.localData.localField
      letI := D.extensionAlgebra
      letI := D.extensionScalarTower
      let G := LocalPoints σ (rationalPrimePlace p)
      let idG := MonoidHom.id G
      let X : Set G := {x | IsStablyConjugate gamma x}
      let Y : Set D.ExtensionPoints := {delta | D.IsNormOf gamma delta}
      IsRegularSemisimple D.geometric gamma →
        Nonempty (ConjugacyRepresentatives idG X) ∧
        Nonempty (ConjugacyRepresentatives D.twist Y) ∧
        ∀ (mF : Measure G) (mU : Measure D.ExtensionPoints),
          mF.IsHaarMeasure → mU.IsHaarMeasure →
          mF.IsMulRightInvariant → mU.IsMulRightInvariant →
          mF (c.level : Set G) = 1 → mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
          ∃ (oF : RegularOrbitalMeasures idG mF X) (oU : RegularOrbitalMeasures D.twist mU Y)
            (V : CentralizerTangentVolume gamma) (Q : QuasiSplitCentralizer p)
            (IF : ∀ x : X, CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) (x : G))
            (IU : ∀ delta : Y, CentralizerModel (p := p) D.extensionFrobenius
              (delta : D.ExtensionPoints)),
            (∀ x : X, Q.action.IsEtaleInnerForm (IF x).group) ∧
            (∀ delta : Y, Q.action.IsEtaleInnerForm (IU delta).group) ∧
            (∀ x : X, V.AssociatedOrdinaryHaar (x : G) (oF.centralizer x)) ∧
            (∀ delta : Y,
              V.AssociatedTwistedHaar D (delta : D.ExtensionPoints) (oU.centralizer delta))

end Langlands.Shimura.KottwitzLocal
