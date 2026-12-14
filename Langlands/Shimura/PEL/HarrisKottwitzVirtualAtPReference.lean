import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPReframe
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWeilTower

/-! # A rational correction at the distinguished prime for a virtual reference -/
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
    (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
open VirtualDatum
open AlgebraInvolution

/-- The local matching condition for some rational change in the fixed field. -/
def HasAtPChange (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier)
    (Z : VirtualReference C P v r hAway t.rational) (Δ : VirtualDieudonne p (LocalResidueClosure v.1)) : Prop :=
  ∃ b : VirtualChange (D := D) t.rational, Z.X.MatchesAtP U Δ t.delta (Z.ρ b.val.val)


include hm in
theorem exists_atP_change (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (hv : (PadicAlgCl.valued p).v (U.embedding (Points.multiplier D.rationalInvolution
      U.field.Carrier t.delta).val) = (PadicAlgCl.valued p).v p)
    (halt : AlternatingFrame (P := P) (B := Z.X.abelian) (Y := Z.X.dualWitness) (Δ := Δ)
      (weilTowerIso P Z.X.dualWitness Δ) Z.X.polarization)
    (hF : letI := Δ.charP
          letI := Δ.perfect
          HasFrobeniusFrame (B := Z.X.abelian) U t Δ Z.X.action Z.X.frobenius) : HasAtPChange U t Z Δ := by
  let := Δ.charP
  let := Δ.perfect
  let i := weilTowerIso P Z.X.dualWitness Δ
  have hi := isWeilDual_weilTowerIso P Z.X.dualWitness Δ
  have hπ : Z.X.dualWitness.rationalPullback P Z.X.dualWitness Z.X.frobenius.asHom
      Z.X.polarization = (D.rationalInvolution.multiplier t.rational).val • Z.X.polarization := by
    rw [← Z.multiplier]
    exact Z.X.polarized
  have hc := hasLocalComparison (P := P) (B := Z.X.abelian) (Y := Z.X.dualWitness)
    C U t hm hv Δ i Z.X.polarization Z.X.action Z.X.frobenius
    Z.ρ hD hreg hi Z.X.isPolarization hπ halt Z.centre Z.generator Z.X.rosati Z.adjoint
  have hinter (x : D.similitudeSubfield t.rational) := (Z.commutant (Z.ρ x)).mp ⟨x, rfl⟩
  exact exists_virtual_frame (P := P) (B := Z.X.abelian) (Y := Z.X.dualWitness)
    C U t Δ i Z.X.polarization Z.X.action Z.X.frobenius Z.ρ hD hi
    Z.adjoint (fun b a => (hinter b).2 a) (fun b => (hinter b).1) hc hF

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
