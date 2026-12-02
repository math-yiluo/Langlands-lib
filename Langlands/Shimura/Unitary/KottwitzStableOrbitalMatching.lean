import Langlands.BaseChange.RegularOrbitalProfiles
import Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer
import Langlands.Shimura.Unitary.KottwitzSphericalBaseChange

/-! # Signed stable orbital matching for Kottwitz's local test functions -/

noncomputable section

open NumberField MeasureTheory
open scoped BigOperators

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula

/-- A finite family containing one representative of each twisted conjugacy
class in the specified set. The identity twist gives ordinary conjugacy. -/
structure ConjugacyRepresentatives {G : Type*} [Group G] (twist : G →* G)
    (X : Set G) where
  count : ℕ
  rep : Fin count → X
  covers : ∀ x : X, ∃ i, IsTwistedConjugate ⊤ twist (rep i : G) x.val
  distinct : ∀ i k, IsTwistedConjugate ⊤ twist (rep i : G) (rep k : G) → i = k

local instance pointsMeasurableSpace {A : Type w} [Ring A] [Algebra ℚ A]
    (ρ : AlgebraInvolution ℚ A) (S : Type*) [CommRing S] [Algebra ℚ S]
    [TopologicalSpace S] : MeasurableSpace (ρ.Points S) :=
  borel _

local instance points_borelSpace {A : Type w} [Ring A] [Algebra ℚ A]
    (ρ : AlgebraInvolution ℚ A) (S : Type*) [CommRing S] [Algebra ℚ S]
    [TopologicalSpace S] : BorelSpace (ρ.Points S) :=
  ⟨rfl⟩

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- The stable orbital integral with the supplied centralizer signs and
quotient measures. The identity twist gives the ordinary stable sum. -/
def ConjugacyRepresentatives.signedOrbitalIntegral {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {twist : G →* G} {X : Set G} (r : ConjugacyRepresentatives twist X)
    {m : Measure G} (o : RegularOrbitalMeasures twist m X)
    (sign : Fin r.count → ℂ) (f : G → ℂ) : ℂ :=
  ∑ i : Fin r.count, sign i * twistedOrbitalIntegral twist (r.rep i : G) (o.quotient (r.rep i)) f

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

/-- The stable fundamental lemma for the cocharacter test function and its
spherical base-change image, at every semisimple element of the base group.
Both stable sums use the Kottwitz sign of each representative's centralizer. -/
def StableOrbitalMatchingIdentity (B : SphericalBaseChange hΦ D) : Prop :=
  letI := D.extension.localData.topology
  letI := D.extension.localData.valuativeRel
  letI := D.extension.localData.localField
  letI := D.extensionAlgebra
  letI := D.extensionScalarTower
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let f := complexHeckeFunction B.fj
  let phi := complexHeckeFunction D.phi
  IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
  ∀ gamma : G, IsSemisimple D.geometric gamma →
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
          (rU.rep i : D.ExtensionPoints)),
        (∀ i, Q.action.IsEtaleInnerForm (IF i).group) →
        (∀ i, Q.action.IsEtaleInnerForm (IU i).group) →
        (∀ i, V.AssociatedHaar (AlgHom.id ℚ (BaseField p)) (baseEmbedding p)
          (rF.rep i : G) (baseGeometricPoints (rF.rep i : G)) (oF.centralizer (rF.rep i))) →
        (∀ i, V.AssociatedHaar (D.extension.frobenius.toAlgHom.restrictScalars ℚ)
          (D.extension.embedding.restrictScalars ℚ) (rU.rep i : D.ExtensionPoints)
          (D.extensionGeometricPoints (D.norm (rU.rep i : D.ExtensionPoints)))
          (oU.centralizer (rU.rep i))) →
        let SO := rF.signedOrbitalIntegral oF (fun i => centralizerSign Q (IF i).group) f
        let STO := rU.signedOrbitalIntegral oU (fun i => centralizerSign Q (IU i).group) phi
        (∀ i, Integrable (twistedOrbitFunction idG (rF.rep i : G) f)
          (oF.quotient (rF.rep i))) ∧
        (∀ i, Integrable (twistedOrbitFunction D.twist (rU.rep i : D.ExtensionPoints) phi)
          (oU.quotient (rU.rep i))) ∧
        SO = STO ∧ ((¬ ∃ delta, D.IsNormOf gamma delta) → SO = 0)

end Langlands.Shimura.KottwitzLocal
