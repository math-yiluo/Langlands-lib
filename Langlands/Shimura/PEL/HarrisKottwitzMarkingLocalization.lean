import Langlands.Shimura.PEL.HarrisKottwitzMarkingAtP
import Langlands.Shimura.PEL.HarrisKottwitzMarkingReal
import Langlands.Shimura.PEL.HarrisKottwitzMarkedClasses

/-! # Localizing a rational identification of a realized virtual object -/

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

/-- A realization of the triple equipped with an unpolarized rational identification
respecting both the algebra action and the virtual Frobenius. -/
structure IdentifiedRealization (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier)
    (Z : VirtualReference C P v r hAway t.rational)
    (Δ : VirtualDieudonne p (LocalResidueClosure v.1)) (Y : V) where
  realizes : Y.Realizes compatibility U t hAway Δ
  iso : Rationalization.of Z.X.abelian ≅ Rationalization.of Y.abelian
  equivariant : Z.X.Intertwines Y iso.hom

variable [IsScalarTower ℚ E K] [Module.Finite ℚ A]
    (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))
    (hell : IsElliptic D t.rational)
    (hβ : Z.Differences compatibility U t Δ β)
    {Y : VirtualDatum C P v r} (I : Z.IdentifiedRealization compatibility U t Δ Y)

include hD hreg hm hell hβ I in
omit [IsScalarTower ℚ E K] in
theorem IdentifiedRealization.locallyMarked : Z.LocallyMarked U t β Y := by
  have hy := I.realizes
  obtain ⟨M, _⟩ := exists_marking (Z := Z) (β := β.away) hD hreg hβ.1 hy.2.1
    I.iso I.equivariant (Z.multiplier.trans hy.1.symm)
  exact ⟨M.change, ⟨M.equivalent_away (β := β.away) hD hreg hβ.1 hy.2.1,
    Marking.equivalent_atP U t hm Z Δ hD β.atP M hreg hβ.2 hy.2.2,
    M.equivalent_real hD hell⟩, M.changedBy (t := t) (U := U)⟩

include hD hreg hm hell hβ I in
theorem IdentifiedRealization.unique_class (h₀ : β.Localizes b₀) :
    ∃! i : H × R, Y.Isogenous (hasseObject hD hreg hβ h₀ i) :=
  (locallyMarked_iff_unique hD hreg hβ h₀ Y).mp (I.locallyMarked hD hreg hm hell hβ)

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
