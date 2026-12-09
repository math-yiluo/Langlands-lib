import Langlands.Shimura.Unitary.KottwitzSphericalFundamentalLemma
import Langlands.Shimura.Unitary.KottwitzChartStableMatching
import Langlands.Shimura.Unitary.KottwitzRegularStableMatching

noncomputable section

open NumberField MeasureTheory
open scoped BigOperators ENNReal TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- **Stable base change matching at the regular semisimple elements.** The clauses of
`UnramifiedExtensionDatum.StableMatching X f φ` at the elements `γ` of `G(ℚ_p)` that are
regular semisimple in the geometric chart of `X`: the same normalizations of the Haar
measures and of the centralizer measures, the same signed stable orbital integral of `f` and
stable twisted orbital integral of `φ`, their convergence, their equality, and the vanishing
of the first when `γ` is not a norm. -/
def UnramifiedExtensionDatum.RegularStableMatching {l : ℕ}
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l)
    (f : LevelHecke.LevelHeckeAlgebra ℚ c.level)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup) : Prop :=
  letI := X.extension.localData.topology
  letI := X.extension.localData.valuativeRel
  letI := X.extension.localData.localField
  letI := X.extensionAlgebra
  haveI : IsScalarTower ℚ (BaseField p) X.extension.field.Carrier :=
    IsScalarTower.of_algebraMap_eq' X.extension.baseMap.comp_algebraMap.symm
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let fC := complexHeckeFunction f
  let phiC := complexHeckeFunction φ
  ∀ gamma : G, IsRegularSemisimple X.geometric gamma →
    let Xs : Set G := {x | IsStablyConjugate gamma x}
    let Ys : Set X.ExtensionPoints := {x | X.IsNormOf gamma x}
    Nonempty (ConjugacyRepresentatives idG Xs) ∧
    Nonempty (ConjugacyRepresentatives X.twist Ys) ∧
    ∀ (rF : ConjugacyRepresentatives idG Xs) (rU : ConjugacyRepresentatives X.twist Ys)
      (mF : Measure G) (mU : Measure X.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (X.extensionSubgroup : Set X.ExtensionPoints) = 1 →
      ∀ (oF : RegularOrbitalMeasures idG mF Xs) (oU : RegularOrbitalMeasures X.twist mU Ys)
        (V : CentralizerTangentVolume gamma)
        (Q : QuasiSplitCentralizer p)
        (IF : ∀ i, CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p))
          (rF.rep i : G))
        (IU : ∀ i, CentralizerModel (p := p) X.extensionFrobenius
          (rU.rep i : X.ExtensionPoints))
        (innerF : ∀ i, Q.action.IsEtaleInnerForm (IF i).group)
        (innerU : ∀ i, Q.action.IsEtaleInnerForm (IU i).group),
        (∀ i, V.AssociatedOrdinaryHaar (rF.rep i : G) (oF.centralizer (rF.rep i))) →
        (∀ i, V.AssociatedExtensionHaar X (rU.rep i : X.ExtensionPoints)
          (oU.centralizer (rU.rep i))) →
        let SO := rF.signedOrbitalIntegral oF
          (fun i => centralizerSign Q (IF i).group (innerF i)) fC
        let STO := rU.signedOrbitalIntegral oU
          (fun i => centralizerSign Q (IU i).group (innerU i)) phiC
        (∀ i, Integrable (twistedOrbitFunction idG (rF.rep i : G) fC)
          (oF.quotient (rF.rep i))) ∧
        (∀ i, Integrable (twistedOrbitFunction X.twist (rU.rep i : X.ExtensionPoints) phiC)
          (oU.quotient (rU.rep i))) ∧
        SO = STO ∧ ((¬ ∃ delta, X.IsNormOf gamma delta) → SO = 0)

end Langlands.Shimura.KottwitzLocal

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

/-- **The stable base change fundamental lemma for the spherical Hecke algebra at the regular
semisimple elements** (Clozel 1990, Theorem 1.1, with Labesse 1990). The hypotheses of
`SimilitudeSphericalFundamentalLemma`; `B.hom φ` and `φ` match at every element that is
regular semisimple in the geometric chart. It follows from
`SimilitudeSphericalFundamentalLemma`, since a regular semisimple element is semisimple. -/
def RegularSimilitudeSphericalFundamentalLemma : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
    (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (l : ℕ)
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l) (B : X.SphericalBaseChange hΦ)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup),
    X.RegularStableMatching (B.hom φ) φ

/-- **The fundamental lemma for unit elements at the regular semisimple elements**
(Kottwitz 1986). The hypotheses of `SimilitudeUnitFundamentalLemma`; the characteristic
functions of the two hyperspecial subgroups match at every element that is regular
semisimple in the geometric chart. -/
def RegularSimilitudeUnitFundamentalLemma : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p) (l : ℕ)
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l),
    X.RegularStableMatching 1 1

/-- **Regular matching of Kottwitz's test functions on every chart.** At every rational prime
`p`, every unramified chart `c` at `p` (split there or not), every `θ`, every test datum of
positive degree and every spherical base change of it, the matching holds at the regular
semisimple elements: `RegularStableOrbitalMatchingOn` on the family `ChartFamily.all`. -/
def RegularStableOrbitalMatchingOnAllStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n : ℕ)
    (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ),
    RegularStableOrbitalMatchingOn.{u, v, w, uU} hΦ nfun (ChartFamily.all σ n)

/-- The regular fundamental lemma for the spherical Hecke algebra gives the regular matching
of Kottwitz's test functions on every chart. A test datum `D` of degree `[k_ν : ℚ_p] · j`
defines an `UnramifiedExtensionDatum` of that degree with the same chart, geometric chart,
extension and levels, the four fields of a spherical base change `B` of `D` form a spherical
base change of that datum, and `StableOrbitalMatchingAt B γ` at a regular semisimple `γ` is
the clause at `γ` of the regular matching of `B.hom D.phi` and `D.phi` for that datum. The
proof is the packaging of `SimilitudeSphericalFundamentalLemmaImpliesKottwitz`, read at the
regular semisimple elements. -/
def RegularSimilitudeSphericalFundamentalLemmaImpliesKottwitz : Prop :=
  RegularSimilitudeSphericalFundamentalLemma.{u, v, w, uU} →
    RegularStableOrbitalMatchingOnAllStatement.{u, v, w, uU}

end Langlands.Shimura.KottwitzLocal
