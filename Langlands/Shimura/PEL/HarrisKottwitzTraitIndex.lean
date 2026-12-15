import Langlands.Shimura.PEL.HarrisKottwitzTraitPosition
import Langlands.Shimura.PEL.HarrisKottwitzTraitTestClass

/-! # The regular triple index of a framed Hecke fixed point -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar
  FixedTuple.traitResidueRingChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

local notation "κ" => LocalResidueClosure v.1
open HarrisKottwitzPrimeLocalTuple

variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
local notation "k₀" => ResidueField (CMIntegralTraitRing v.1)

namespace CrystalPeriod
open KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open IsDedekindDomain.HeightOneSpectrum
set_option maxRecDepth 4000
attribute [local instance] coefficientAlgebra
private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed k₀

open KottwitzDual
open scoped KottwitzLocal
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
section Regular
variable [Module.Finite ℚ A]
    {U : TameLevel D p}
    {g : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p}
    {RW : IntegralRepresentation Dat P hAway compatibility
      (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))}
    {m : ℕ} {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW
      (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹))
      (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹))
      (traitGeometricFrobenius v m) y)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (.of (LocalResidueClosure v.1))))

variable
    (η : t.representative.tuple.AwayFrame hAway compatibility (traitAwayPoint v))
    (hη : t.representative.level.orbit (traitAwayPoint v) =
      TameOrbit.mk _ (fun x => η.1 x))
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : f (t.traitFramedFrobenius η hη) ≠ 0)
variable {θ : ℂ →+* PadicAlgCl p}
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)

/-- The twisted point with coefficients obtained from the primitive realization. -/
def traitPrimitivePoint : D.rationalInvolution.Points T.extension.field.Carrier :=
  (traitTestFrame t (VirtualDieudonne.primitiveSource p κ)
    (VirtualDieudonne.primitiveSource_coherentDual p κ).some hm hv Kp T).point

local notation "δ₀" => traitPrimitivePoint t c T hm hv Kp
local notation "tπ" => traitCMTriple t η hη c hdiv q₀ hq cq wq f hs hf T.extension δ₀

include he in
/-- The concrete trait frame makes the regular triple admissible. -/
theorem traitPrimitive_admissible : VirtualAdmissible T.extension C T.geometric tπ := by
  let d := VirtualDieudonne.primitiveSource p κ
  let w := (VirtualDieudonne.primitiveSource_coherentDual p κ).some
  exact traitCMTriple_supported t η hη c hdiv q₀ hq cq wq f hs hf (d.withDual w) T δ₀ hm hv
    (traitTestFrame t d w hm hv Kp T).comparison (traitTestFrame_supported t d w hm hv Kp T he)

/-- The regular class assigned to a framed Hecke fixed point. -/
def traitRegularIndex : frobeniusRegularEllipticClasses T :=
  (traitPrimitive_admissible t η hη c hdiv q₀ hq cq wq f hs hf T hm hv Kp he).index (T := T) hdiv

/-- The class is uniquely characterized by the three conjugacies. -/
theorem traitRegularIndex_eq_iff (i : frobeniusRegularEllipticClasses T) :
    i = traitRegularIndex t η hη c hdiv q₀ hq cq wq f hs hf T hm hv Kp he ↔
    KottwitzTriple.Equivalent (T.extension.frobenius.restrictScalars ℚ)
      (tripleRepresentative D C T i.val) tπ :=
  (traitPrimitive_admissible t η hη c hdiv q₀ hq cq wq f hs hf T hm hv Kp he).eq_index_iff (T := T) hdiv i

end Regular
end CrystalPeriod
end Langlands.Shimura.PEL.KottwitzPointCount
