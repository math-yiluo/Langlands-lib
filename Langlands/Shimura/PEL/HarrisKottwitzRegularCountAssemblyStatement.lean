import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameStatement
import Langlands.Shimura.PEL.HarrisKottwitzRegularPointCount

/-! # The regular Harris point count from markings of fixed points -/
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Coefficients.AdicSystem
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open IsLocalRing VirtualDatum
set_option synthInstance.maxHeartbeats 300000

/-- In the specified rational comparisons, each point in the isogeny class
has a marking giving both coordinates of an admissible pair. -/
def MarkedFrameReverseStatement : Prop :=
  ∀ {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
    [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
    [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap F₀ K) τ₀)}
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {U : TameLevel D p} {RU : IntegralRepresentation Dat P hAway compatibility U}
    {g : D.rationalInvolution.PrimeToPoints p}
    {RW : IntegralRepresentation Dat P hAway compatibility
      (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))} {m : ℕ}
    (hU : TameLevelSufficientlySmall D p U)
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀))
    (f : D.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f)
    (hf : ∀ x ∈ DoubleCoset.doubleCoset g (CompactOpenLevel.inverseOpposite U).subgroup
      (CompactOpenLevel.inverseOpposite U).subgroup, f x ≠ 0)
    {θ : ℂ →+* PadicAlgCl p}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction
      (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
    (i : frobeniusRegularEllipticClasses T)
    (Z₀ : VirtualDatum C P v (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m))
    (away : AwayComparison hAway compatibility Z₀ (tripleRepresentative D C T i.val).away)
    (crystal : CrystalComparison T.extension Z₀ (fixedPointDieudonne v)
      (tripleRepresentative D C T i.val).delta)
    (z : fixedPointIsogenyClass (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z₀),
    ∃ x : TripleConjugators U (MulOpposite.op g⁻¹).unop⁻¹ T (tripleRepresentative D C T i.val),
      Nonempty (MarkedFrame (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i
        Z₀ (fixedPointDieudonne v) away crystal x z)

/-- Markings of fixed points suffice to deduce the regular count for every
coefficient representation in the Harris setting. -/
def RegularCountAssemblyStatement
    {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
    [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀] [IsCMField K]
    [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap F₀ K) τ₀))
    (P : Prerequisites.{0}) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (h : RationalProfiniteIntegerAdeleComparison)
    {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
    {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff]
    (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff) : Prop :=
  MarkedFrameReverseStatement → HarrisKottwitzRegularPointCountStatement D C P compatibility h ρ

end Langlands.Shimura.PEL.KottwitzPointCount
