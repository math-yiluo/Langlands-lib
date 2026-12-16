import Langlands.Shimura.PEL.HarrisKottwitzChangeHasse
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeRealizationProof

/-! # Isogeny classes with a local marking on one virtual reference -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.GroupScheme

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable {E K A : Type}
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
    {U : FrobeniusExtension.{0} p r}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {t : KottwitzTriple D p U.field.Carrier}
    {Z : VirtualReference C P v r hAway t.rational}
    {Δ : VirtualDieudonne p (LocalResidueClosure v.1)}
    {β : VirtualDifferences (D := D) t.rational p}
    {b₀ : VirtualChange (D := D) t.rational}

namespace VirtualReference

local notation "V" => VirtualDatum C P v r
local notation "H" => NumberFieldHasseKernel ℚ D.rationalGroupScheme
local notation "R" => NumberFieldHasseKernel.Relative (rationalCentralizer D t.rational).hom

/-- A marking by a rational change with the specified local classes. -/
def LocallyMarked (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier)
    (Z : VirtualReference C P v r hAway t.rational)
    (β : VirtualDifferences (D := D) t.rational p) (X : V) : Prop :=
  ∃ b, β.Localizes b ∧ Z.ChangedBy U t b X

variable [IsScalarTower ℚ E K] [Module.Finite ℚ A]
    (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (hβ : Z.Differences compatibility U t Δ β) (h₀ : β.Localizes b₀)

include hD hreg hβ h₀ in
private theorem hasseRealization (i : H × R) :
    ∃ Y : V, Z.ChangedBy U t (VirtualChange.hasseChange hD hreg C b₀ i) Y ∧
      Y.Realizes compatibility U t hAway Δ :=
  harrisKottwitzVirtualChangeRealization D C P v hAway U compatibility t Z Δ hD hreg β _ hβ
    (VirtualChange.hasseChange_localizes hD hreg C h₀ i)

include hD hreg hβ h₀ in
/-- Choose a marked object realizing the prescribed local data for each pair of Hasse parameters. -/
def hasseObject (i : H × R) : V := (hasseRealization hD hreg hβ h₀ i).choose

include hD hreg hβ h₀ in
theorem hasseObject_changedBy (i : H × R) :
    Z.ChangedBy U t (VirtualChange.hasseChange hD hreg C b₀ i) (hasseObject hD hreg hβ h₀ i) :=
  (hasseRealization hD hreg hβ h₀ i).choose_spec.1

include hD hreg hβ h₀ in
theorem hasseObject_realizes (i : H × R) :
    (hasseObject hD hreg hβ h₀ i).Realizes compatibility U t hAway Δ :=
  (hasseRealization hD hreg hβ h₀ i).choose_spec.2

include hD hreg hβ h₀ in
theorem hasseObject_isogenous_iff (i j : H × R) :
    (hasseObject hD hreg hβ h₀ i).Isogenous (hasseObject hD hreg hβ h₀ j) ↔ i = j :=
  ((hasseObject_changedBy hD hreg hβ h₀ i).isogenous_iff_equivalent
    (hasseObject_changedBy hD hreg hβ h₀ j) hD hreg).trans
      (VirtualChange.hasseChange_equivalent_iff hD hreg C b₀ i j)

include hD hreg hβ h₀ in
theorem locallyMarked_iff_unique (X : V) :
    Z.LocallyMarked U t β X ↔ ∃! i : H × R, X.Isogenous (hasseObject hD hreg hβ h₀ i) := by
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨i, hi⟩ := VirtualChange.exists_equivalent_hasseChange hD hreg C h₀ hb
    have he := (hx.isogenous_iff_equivalent (hasseObject_changedBy hD hreg hβ h₀ i) hD hreg).mpr hi
    refine ⟨i, he, fun j hj => ?_⟩
    exact (hasseObject_isogenous_iff hD hreg hβ h₀ j i).mp (hj.symm.trans he)
  · rintro ⟨i, hi, _⟩
    exact ⟨_, VirtualChange.hasseChange_localizes hD hreg C h₀ i,
      (hasseObject_changedBy hD hreg hβ h₀ i).iff_isogenous.mpr hi⟩

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
