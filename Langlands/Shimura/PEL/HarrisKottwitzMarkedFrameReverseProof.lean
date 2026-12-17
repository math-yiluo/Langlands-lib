import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameReverse
import Langlands.Shimura.PEL.HarrisKottwitzRegularCountAssemblyStatement
import Langlands.Shimura.PEL.HarrisKottwitzMarkingTupleFrame
import Langlands.Shimura.PEL.HarrisKottwitzMarkingPosition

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
set_option maxHeartbeats 4500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
open scoped KottwitzLocal
open VirtualDatum HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 300000

namespace MarkedFrame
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
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {U : TameLevel D p}
  (g : D.rationalInvolution.PrimeToPoints p)
local notation "g₀" => MulOpposite.op g⁻¹
variable (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹)))
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀
variable {D v g RW}
variable {m : ℕ}
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable {θ : ℂ →+* PadicAlgCl p}
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
local notation "J" => frobeniusRegularEllipticClasses T
local notation "r" => fun i : J => tripleRepresentative D C T i.val
open IsLocalRing
local notation "e₀" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1))
local notation "V₀" => VirtualDatum C P v (e₀ * m)

include hm Kp he in
/-- The integral trait frame satisfies the two source requirements at the
same embedding of the test field. -/
private theorem sourceFrames_nonempty (i : J) {Z₀ : V₀}
    (crystal : CrystalComparison T.extension Z₀ (fixedPointDieudonne v) ((r) i).delta)
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y) :
    Nonempty (sourceFrames c T hv i crystal t) := by
  let := (fixedPointDieudonne v).charP
  let := (fixedPointDieudonne v).perfect
  let := crystal.ι.toAlgebra
  let B := markingTupleFrame t hm hv Kp T Z₀ crystal
  let a := traitCrystalScale t hm (traitCMTriple_period (C := C) (m := m) c T hv)
  exact ⟨⟨B, a, markingTupleFrame_pairing t hm hv Kp T Z₀ crystal,
    markingPosition t c T hm hv Kp he Z₀ crystal B⟩⟩

end MarkedFrame

/-- Every fixed point in the given isogeny class admits a marking in the
specified rational comparisons. -/
theorem markedFrameReverse : MarkedFrameReverseStatement := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D F₀ _ _ _ _ _ τ₀ C p _ v Dat P compatibility
    h hAway U RU g RW m hU c hdiv q₀ _ hq cq wq f hs hf θ T hm hv Kp he i Z₀ away crystal z
  refine MarkedFrame.exists_of_sourceFrames (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f
    hs hf T hm hv Kp he i away crystal z ?_
  let t := IntegralRepresentation.traitVirtualTuple v RW RU
    (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹))
    (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹)) m hU z.val.val
  exact (MarkedFrame.sourceFrames_nonempty (RW := RW) c T hm hv Kp he i crystal t).some

end Langlands.Shimura.PEL.KottwitzPointCount
