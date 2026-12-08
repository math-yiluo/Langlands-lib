import Langlands.Shimura.Unitary.UnitarySphericalFundamentalLemma

/-! # The stable base change fundamental lemma at regular semisimple unitary elements

The regular semisimple chart forms of Clozel's spherical fundamental lemma (1990, Theorem
1.1, pp. 255–256) and Kottwitz's unit fundamental lemma (1986, pp. 238–239 and 243–244).
The ordinary and twisted centralizers in the matching are tori and have Kottwitz sign one.
-/

noncomputable section

open NumberField MeasureTheory
open scoped ENNReal CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.Global Langlands.Global.AdelicFunctoriality
open KottwitzUnramified KottwitzLocal BaseChange TraceFormula
open Langlands.Shimura.CentralSimpleUnitaryData (unitaryLevel)

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {n p : ℕ} [Fact p.Prime]

section Matching

variable {D : CentralSimpleUnitaryData E K A n}
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- A point of `G₀(ℚ_p)` is regular semisimple when its chart matrix at every place of `K`
above `p` has separable characteristic polynomial. -/
def IsUnitaryRegularSemisimple (gamma : UnitaryPoints p D) : Prop :=
  ∀ w : FinitePlacesAbove K (rationalPrimePlace p),
    ((chartUnit c gamma : MatrixProduct K (rationalPrimePlace p) n) w).charpoly.Separable

/-- Stable orbital matching on a unitary chart at regular semisimple points. With the two
levels of volume one and the centralizer measures associated to a common tangent volume,
the ordinary and twisted orbital integrals are integrable and their stable sums agree.
The ordinary stable sum vanishes at a point with empty twisted norm fibre. -/
def UnitaryRegularStableMatching (f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c))
    (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)) : Prop :=
  let G := UnitaryPoints p D
  let H := LinearPoints K n p
  let idG := MonoidHom.id G
  let fC := complexHeckeFunction f
  let phiC := complexHeckeFunction φ
  ∀ gamma : G, IsUnitaryRegularSemisimple c gamma →
    let Xs : Set G := {x | IsUnitaryStablyConjugate gamma x}
    let Ys : Set H := {x | IsUnitaryNormOf c gamma x}
    Nonempty (ConjugacyRepresentatives idG Xs) ∧
    Nonempty (ConjugacyRepresentatives (chartTwist c) Ys) ∧
    ∀ (rF : ConjugacyRepresentatives idG Xs) (rU : ConjugacyRepresentatives (chartTwist c) Ys)
      (mF : Measure G) (mU : Measure H),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (unitaryLevel c : Set G) = 1 → mU (linearLevel K n p : Set H) = 1 →
      ∀ (oF : RegularOrbitalMeasures idG mF Xs) (oU : RegularOrbitalMeasures (chartTwist c) mU Ys)
        (V : UnitaryTangentVolume gamma),
        (∀ i, V.AssociatedUnitaryHaar (rF.rep i : G) (oF.centralizer (rF.rep i))) →
        (∀ i, V.AssociatedLinearHaar c (rU.rep i : H) (oU.centralizer (rU.rep i))) →
        let SO := rF.signedOrbitalIntegral oF (fun _ => 1) fC
        let STO := rU.signedOrbitalIntegral oU (fun _ => 1) phiC
        (∀ i, Integrable (twistedOrbitFunction idG (rF.rep i : G) fC)
          (oF.quotient (rF.rep i))) ∧
        (∀ i, Integrable (twistedOrbitFunction (chartTwist c) (rU.rep i : H) phiC)
          (oU.quotient (rU.rep i))) ∧
        SO = STO ∧ ((¬ ∃ delta, IsUnitaryNormOf c gamma delta) → SO = 0)

end Matching

/-- Clozel's stable base change fundamental lemma for spherical Hecke functions at regular
semisimple elements. At an unramified prime with a standard chart `c`, `B.hom φ` and `φ`
match for every spherical base change `B` and every spherical Hecke function `φ`. -/
def UnitaryRegularSphericalFundamentalLemma : Prop :=
  ∀ (E K A : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    (n : ℕ) (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n),
    IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (B : UnitarySphericalBaseChange c)
      (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)),
      UnitaryRegularStableMatching c (B.hom φ) φ

/-- Kottwitz's stable base change fundamental lemma for the unit elements at regular
semisimple elements. At an unramified prime with a standard chart `c`, the characteristic
functions of the two hyperspecial levels match. -/
def UnitaryRegularUnitFundamentalLemma : Prop :=
  ∀ (E K A : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    (n : ℕ) (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n),
    IsUnramifiedAt (rationalPrimePlace p) K →
    UnitaryRegularStableMatching c 1 1

end Langlands.Shimura.UnitaryFundamentalLemma
