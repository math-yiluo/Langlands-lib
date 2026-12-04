import Langlands.Shimura.Unitary.KottwitzSplitChartMatchingStatement

/-! # Kottwitz's matching at the split charts: the regular case and the singular passage -/

noncomputable section

open NumberField MeasureTheory
open scoped BigOperators

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section At

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- The clause of `StableOrbitalMatchingIdentity` at one element `gamma` of the base
group: if `gamma` is semisimple, the representatives exist, the orbital integrands are
integrable, the signed stable sums agree, and they vanish when `gamma` is not a norm. -/
def StableOrbitalMatchingAt (B : SphericalBaseChange hΦ D)
    (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  letI := D.extension.localData.topology
  letI := D.extension.localData.valuativeRel
  letI := D.extension.localData.localField
  letI := D.extensionAlgebra
  letI := D.extensionScalarTower
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let f := complexHeckeFunction B.fj
  let phi := complexHeckeFunction D.phi
  IsSemisimple D.geometric gamma →
    let X : Set G := {x | IsStablyConjugate gamma x}
    let Y : Set D.ExtensionPoints := {x | D.IsNormOf gamma x}
    Nonempty (ConjugacyRepresentatives idG X) ∧
    Nonempty (ConjugacyRepresentatives D.twist Y) ∧
    ∀ (rF : ConjugacyRepresentatives idG X) (rU : ConjugacyRepresentatives D.twist Y)
      (mF : Measure G) (mU : Measure D.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
      ∀ (oF : RegularOrbitalMeasures idG mF X) (oU : RegularOrbitalMeasures D.twist mU Y)
        (V : CentralizerTangentVolume gamma)
        (Q : QuasiSplitCentralizer p)
        (IF : ∀ i, CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p))
          (rF.rep i : G))
        (IU : ∀ i, CentralizerModel (p := p) D.extensionFrobenius
          (rU.rep i : D.ExtensionPoints))
        (innerF : ∀ i, Q.action.IsEtaleInnerForm (IF i).group)
        (innerU : ∀ i, Q.action.IsEtaleInnerForm (IU i).group),
        (∀ i, V.AssociatedOrdinaryHaar (rF.rep i : G) (oF.centralizer (rF.rep i))) →
        (∀ i, V.AssociatedTwistedHaar D (rU.rep i : D.ExtensionPoints)
          (oU.centralizer (rU.rep i))) →
        let SO := rF.signedOrbitalIntegral oF (fun i => centralizerSign Q (IF i).group (innerF i)) f
        let STO := rU.signedOrbitalIntegral oU (fun i => centralizerSign Q (IU i).group (innerU i)) phi
        (∀ i, Integrable (twistedOrbitFunction idG (rF.rep i : G) f)
          (oF.quotient (rF.rep i))) ∧
        (∀ i, Integrable (twistedOrbitFunction D.twist (rU.rep i : D.ExtensionPoints) phi)
          (oU.quotient (rU.rep i))) ∧
        SO = STO ∧ ((¬ ∃ delta, D.IsNormOf gamma delta) → SO = 0)

/-- `StableOrbitalMatchingIdentity` is its clause at every element of the base group. -/
theorem stableOrbitalMatchingIdentity_iff_forall_at (B : SphericalBaseChange hΦ D) :
    StableOrbitalMatchingIdentity B ↔
      (IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
        ∀ gamma : LocalPoints σ (rationalPrimePlace p), StableOrbitalMatchingAt B gamma) :=
  Iff.rfl

end At

/-- Regular semisimplicity in the geometric matrix charts: every matrix component of the
image of `gamma` in `ℚ̄_p ⊗ A` has a separable characteristic polynomial, that is,
`n` distinct eigenvalues. -/
def IsRegularSemisimple {E : Type u} {K : Type v} {A : Type w}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
    {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
    (C : GeometricChart c θ) (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  ∀ i : K →+* ℂ,
    (pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) (baseGeometricPoints gamma) i).charpoly.Separable

/-- Kottwitz's stable orbital matching at the split charts, at the regular semisimple
elements of the base group. -/
def SplitChartRegularStableOrbitalMatchingStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime],
    IsSplitAbovePrime E K p →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
      (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
      IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        StableOrbitalMatchingAt B gamma

/-- The passage from regular semisimple to all semisimple elements at the split charts:
if the matching holds at every regular semisimple element, it holds at every element. -/
def SplitChartSingularPassageStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime],
    IsSplitAbovePrime E K p →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
      (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
      IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
      (∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        StableOrbitalMatchingAt B gamma) →
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), StableOrbitalMatchingAt B gamma

/-- The regular case and the singular passage give the matching at the split charts. -/
theorem splitChartStableOrbitalMatching_of_regular_of_passage
    (hreg : SplitChartRegularStableOrbitalMatchingStatement.{u, v, w, uU})
    (hpass : SplitChartSingularPassageStatement.{u, v, w, uU}) :
    SplitChartStableOrbitalMatchingStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D B
  rw [stableOrbitalMatchingIdentity_iff_forall_at]
  intro hK hj
  exact hpass E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj
    (hreg E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj)

end Langlands.Shimura.KottwitzLocal
