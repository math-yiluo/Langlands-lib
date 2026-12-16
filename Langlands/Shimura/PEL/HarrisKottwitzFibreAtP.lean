import Langlands.Shimura.PEL.HarrisKottwitzCrystalPeriodMatch
import Langlands.Shimura.PEL.HarrisKottwitzFibreIsogeny

/-! # The crystalline class of a fixed point in a regular fibre -/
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
set_option maxHeartbeats 700000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
open scoped KottwitzLocal
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open VirtualDatum IsLocalRing
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 300000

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


variable {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)
  (g : D.rationalInvolution.PrimeToPoints p)
local notation "g₀" => MulOpposite.op g⁻¹
variable (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹)))
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀
local notation "a" => traitLevelMap v (RW.levelMap (a₀) RU)
local notation "b" => traitLevelMap v (RW.levelMap (b₀) RU)
local notation "κ" => LocalResidueClosure v.1
local notation "Zbase" => Spec (.of κ)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Zbase)
variable {D v RU g RW}
variable {m : ℕ}
local notation "σ" => D.rationalInvolution
local notation "J₀" => (CompactOpenLevel.inverseOpposite U).subgroup
variable (hU : TameLevelSufficientlySmall D p U)
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : ∀ x ∈ DoubleCoset.doubleCoset g J₀ J₀, f x ≠ 0)
variable {θ : ℂ →+* PadicAlgCl p}
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)

open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

local notation "e₀" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1))

/-- The primitive Dieudonné realization with the coherent dual used for the tuple. -/
def fixedPointDieudonne (v : FinitePlacesAbove K (rationalPrimePlace p)) :
    VirtualDieudonne p (LocalResidueClosure v.1) :=
  (VirtualDieudonne.primitiveSource p (LocalResidueClosure v.1)).withDual
    (VirtualDieudonne.primitiveSource_coherentDual p (LocalResidueClosure v.1)).some

/-- The test field at the period of the geometric fixed point. -/
abbrev fixedPointExtension : FrobeniusExtension.{0} p (e₀ * m) :=
  periodExtension T.extension (traitCMTriple_period (C := C) (m := m) c T hv)

open Langlands.TraceFormula
attribute [local instance] coefficientAlgebra

omit [IsCMField K] in
private theorem tuple_matchesAtP {y : traitGeometricBase v ⟶ RW.scheme}
    (u : FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y)
    (δ : D.rationalInvolution.Points T.extension.field.Carrier)
    (hδ : IsTwistedConjugate ⊤
      ((σ).pointsMap (T.extension.frobenius.restrictScalars ℚ).toAlgHom) δ
      (traitPrimitivePoint u c T hm hv Kp)) :
    (virtualDatumOfFixedTuple u hm).MatchesAtP (fixedPointExtension c T hv)
      (fixedPointDieudonne v) δ 1 := by
  exact matchesAtP_of_frame (Z := T.extension) (δ := δ) (v := v) (virtualDatumOfFixedTuple u hm)
    (traitCMTriple_period (C := C) (m := m) c T hv) (fixedPointDieudonne v) u.traitFrobenius
    (traitVirtualTwist_frobenius u hm) hδ
    (traitTestFrame u (VirtualDieudonne.primitiveSource p κ)
      (VirtualDieudonne.primitiveSource_coherentDual p κ).some hm hv Kp T).comparison

variable (i : frobeniusRegularEllipticClasses T)
local notation "Y₀" => fixedPointRegularFibre (RU := RU) (RW := RW)
    hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i
local notation "τ" => tripleRepresentative D C T i.val
local notation "Y" z:arg => fixedPointVirtualDatum (RU := RU) (RW := RW) hU hm (z : Y₀).val
local notation "t" z:arg => traitVirtualTuple v RW RU a₀ b₀ m hU (z : Y₀).val

/-- The original polarization realizes the twisted entry of the representative. -/
theorem fixedPoint_matchesAtP (z : Y₀) :
    (Y z).MatchesAtP (fixedPointExtension c T hv) (fixedPointDieudonne v) (τ).delta 1 := by
  have heq := (fixedPointRegularIndex_eq_iff hU z.val c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i).mp
    z.property.symm
  exact tuple_matchesAtP c T hm hv Kp (t z) (τ).delta heq.2.2

end Langlands.Shimura.PEL.KottwitzPointCount
