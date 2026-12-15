import Langlands.Shimura.PEL.HarrisKottwitzFibreReduction
import Langlands.Shimura.PEL.HarrisKottwitzFiniteFixedLocus

/-! # Geometry of a single regular fibre and the Harris count -/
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
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
open scoped KottwitzLocal
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀))
  (P : Prerequisites.{0}) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : RationalProfiniteIntegerAdeleComparison)
open MeasureTheory Langlands.BaseChange
local notation "σ" => D.rationalInvolution

/-- The single-label geometric assertion underlying the regular count.
The test is used only to ensure regularity on the chosen double coset. -/
def RegularFibreClassificationStatement : Prop :=
  ∀ (hdiv : D.IsDivision) (p : ℕ) [Fact p.Prime], IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
      (Dat : HarrisKottwitzPrimeLocalDatum D C p)
      (Kp : PrimeLocalHyperspecialLevel D C p Dat)
      (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
      (he : c.level = Kp.level.subgroup) (θ : ℂ →+* PadicAlgCl p)
      (v : FinitePlacesAbove K (rationalPrimePlace p)) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
      (m : ℕ) (hm : 0 < m)
      (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
      (U : TameLevel D p) (hU : TameLevelSufficientlySmall D p U)
      (g : (σ).PrimeToPoints p) (RU : IntegralRepresentation Dat P hAway compatibility U)
      (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹)))
      (μaway : Measure ((σ).PrimeToPoints p))
      (μp : letI := T.extension.localData.topology
            Measure T.ExtensionPoints)
      (I : ∀ i : frobeniusRegularEllipticClasses T,
        RegularTripleOrbitalData T (tripleRepresentative D C T i.val) μaway μp)
      (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
      (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
      (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : (σ).PrimeToPoints p → ℂ)
      (hs : HasRegularAwaySupportAt D q₀ hq cq wq f)
      (hf : ∀ x ∈ DoubleCoset.doubleCoset g (CompactOpenLevel.inverseOpposite U).subgroup
        (CompactOpenLevel.inverseOpposite U).subgroup, f x ≠ 0)
      (i : frobeniusRegularEllipticClasses T),
    Nonempty (fixedPointRegularFibre (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i ≃
      regularFibreParameters (g := g) (U := U) c T I i)

variable {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)

/-- A parametrization for each individual label suffices for all coefficient
systems and all finite linear combinations in the regular count. -/
theorem regularCount_of_classification
    (hc : RegularFibreClassificationStatement D C P compatibility h) :
    HarrisKottwitzRegularPointCountStatement D C P compatibility h ρ := by
  intro hdiv _ p hp hu hAway Dat Kp c he θ j hj θReflex v jReflex T U s hU
    transporter W a b RU RW ℓ lam ι weights L M μaway hμ μp hpμ ha hb I
    q₀ hq₀ hq cq wq character f hs
  let := T.extension.localData.topology
  refine regularCount_of_fibreEquiv hU c hdiv q₀ hq cq wq T hj rfl Kp he I s weights ι RW M hs
    (fun g _ => (M g).finite_fixedPoints hU hj) ?_ hpμ ha hb
  intro g hg i
  exact hc hdiv p hu hAway Dat Kp c he θReflex v rfl j hj T U hU g.val RU (RW g) μaway μp I
    q₀ hq cq wq f hs (awayHeckeCombinationTest_ne_zero_on_coset s weights ι
      ((mem_activeLabels U s weights ι g).mp hg)) i

end Langlands.Shimura.PEL.KottwitzPointCount
