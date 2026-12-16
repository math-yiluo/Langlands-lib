import Langlands.Shimura.Unitary.HarrisClozelSphericalMatching
import Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemma

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma
open CentralSimpleUnitaryData (unitaryLevel)
attribute [local instance high] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

/-- Stable matching on the regular locus suffices for the rational division group test. -/
def IsMatchingAtOfUnitaryRegularStableMatchingStatement : Prop :=
  ∀ {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [DivisionRing A]
    [Algebra E A] [Algebra K A] [IsScalarTower E K A] [Algebra ℚ A]
    [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [FiniteDimensional K A] [Algebra.IsCentral K A]
    [Algebra E (Adeles K)] [IsScalarTower E K (Adeles K)] [Algebra ℚ (Adeles E)]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (mG : Measure (PlaceGroupPoints ℚ (divisionRationalGroup D) (.inr (rationalPrimePlace p))))
    (mU : Measure (UnitaryPoints p D)) [mG.IsHaarMeasure] [mU.IsHaarMeasure]
    [mG.IsMulRightInvariant] [mU.IsMulRightInvariant],
    mG (divisionRationalChartLevel D c : Set (PlaceGroupPoints ℚ (divisionRationalGroup D)
      (.inr (rationalPrimePlace p)))) = 1 →
    mU (unitaryLevel c : Set (UnitaryPoints p D)) = 1 →
    ∀ {f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)}
      {φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)},
      UnitaryRegularStableMatching c f φ →
      IsMatchingAt D (.inr (rationalPrimePlace p)) mG mU (sphericalDivisionFunction D p c φ)
        (complexHeckeFunction f)

/-- At an unramified prime the regular spherical fundamental lemma gives matching
for every spherical test and its image under the specified base change. -/
def IsMatchingAtSphericalOfRegularStatement : Prop :=
  ∀ {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [DivisionRing A]
    [Algebra E A] [Algebra K A] [IsScalarTower E K A] [Algebra ℚ A]
    [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [FiniteDimensional K A] [Algebra.IsCentral K A]
    [Algebra E (Adeles K)] [IsScalarTower E K (Adeles K)] [Algebra ℚ (Adeles E)]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (mG : Measure (PlaceGroupPoints ℚ (divisionRationalGroup D) (.inr (rationalPrimePlace p))))
    (mU : Measure (UnitaryPoints p D)) [mG.IsHaarMeasure] [mU.IsHaarMeasure]
    [mG.IsMulRightInvariant] [mU.IsMulRightInvariant],
    UnitaryRegularSphericalFundamentalLemma → IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (B : UnitarySphericalBaseChange c),
    mG (divisionRationalChartLevel D c : Set (PlaceGroupPoints ℚ (divisionRationalGroup D)
      (.inr (rationalPrimePlace p)))) = 1 →
    mU (unitaryLevel c : Set (UnitaryPoints p D)) = 1 →
    ∀ (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)),
      IsMatchingAt D (.inr (rationalPrimePlace p)) mG mU (sphericalDivisionFunction D p c φ)
        (complexHeckeFunction (B.hom φ))

/-- The regular chart comparison and its spherical specialization. -/
def RegularSphericalMatchingStatement : Prop :=
  IsMatchingAtOfUnitaryRegularStableMatchingStatement ∧ IsMatchingAtSphericalOfRegularStatement

end Langlands.Shimura.HarrisClozel
