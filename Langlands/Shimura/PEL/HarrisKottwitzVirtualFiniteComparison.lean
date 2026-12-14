import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPReference
import Langlands.Shimura.PEL.HarrisKottwitzVirtualInitialReference
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrobeniusFrame

/-! # Local matching from a finite Dieudonné realization -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal

namespace VirtualReference

variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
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
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
local notation "κ" => LocalResidueClosure v.1
open Langlands.CentralSimple VirtualWitt

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable [Module.Finite ℚ A] (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier)
    (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

variable (Z : VirtualReference C P v r hAway t.rational)
open VirtualDatum
open AlgebraInvolution

variable [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p]
    (d : VirtualDieudonne.FiniteSource p (LocalResidueClosure v.1))

/-- The duality from the finite realization gives an alternating form on the reference. -/
def AlternatingAtP (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier)
    (Z : VirtualReference C P v r hAway t.rational)
    (d : VirtualDieudonne.FiniteSource p (LocalResidueClosure v.1)) : Prop :=
  AlternatingFrame (P := P) (B := Z.X.abelian) (Y := Z.X.dualWitness) (Δ := d.data)
    (weilTowerIso P Z.X.dualWitness d.data) Z.X.polarization

include hm in
theorem exists_atP_change_of_finite (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (hv : (PadicAlgCl.valued p).v (U.embedding (Points.multiplier D.rationalInvolution
      U.field.Carrier t.delta).val) = (PadicAlgCl.valued p).v p)
    (halt : AlternatingAtP U t Z d) : HasAtPChange U t Z d.data := by
  apply exists_atP_change U t hm Z d.data hD hreg hv halt
  let := (unramified U κ).embedding.toAlgebra
  obtain ⟨f⟩ := nonempty_frame U t.delta Z.X.toVirtualTwist Z.X.action d
    (initial U t hm Z hD d.data hreg)
  exact ⟨f.η, f.injective, f.span, f.frobenius⟩

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
