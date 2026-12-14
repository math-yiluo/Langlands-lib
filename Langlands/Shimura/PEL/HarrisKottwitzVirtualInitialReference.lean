import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittReference
import Langlands.Shimura.PEL.HarrisKottwitzVirtualNormConjugator
import Langlands.Shimura.PEL.HarrisKottwitzVirtualInitialComparison
import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonOperators

/-! # The initial comparison on a regular virtual reference -/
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
local notation "J" => U.field.Carrier
local notation "g" => ((D.rationalInvolution.underlyingUnit t.rational) : A)

section General
variable {k N : Type} [Field k] [IsAlgClosed k] [Field N] [Algebra K N]
    {B : AbelianScheme (Spec (CommRingCat.of k))} (Δ : VirtualDieudonne p k)
    (u : A →ₐ[ℚ] End0 B) (π : End0 B)
local notation "H" => FractionRing (WittVector p k)

/-- The comparison at the given delta has an invertible member before
imposing one-step Frobenius equivariance. -/
def HasInitialComparison : Prop :=
  letI := Δ.charP
  letI := Δ.perfect
  letI := (unramified U k).embedding.toAlgebra
  let T := operators U t.delta Δ u π
  ∃ η : T.space, Function.Bijective (T.extend η)

include hm in
theorem initial_of_bimodule (i : N →ₐ[K] A) (w : N →+* End0 B)
    (b : N) (hi : i b = g) (hw : w b = π) (h : HasWittBimodule B Δ i u w) :
    HasInitialComparison U t Δ u π := by
  let := Δ.charP
  let := Δ.perfect
  let : CharZero H := charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  let := (unramified U k).embedding.toAlgebra
  let : IsScalarTower ℚ J H := IsScalarTower.of_algebraMap_eq fun q =>
    (map_ratCast (algebraMap J H) q).symm
  let T := operators U t.delta Δ u π
  obtain ⟨e, ha, hg⟩ := h
  refine T.initial (t.normConjugator U hm) g (fun _ _ => rfl) (t.normConjugator_period U hm) e ha ?_
  have hb := hg b
  rw [hi, hw] at hb
  exact hb

end General

private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

variable (Z : VirtualReference C P v r hAway t.rational)
include hm in
/-- Matching of the norm provides the initial comparison for any regular reference. -/
theorem initial (hD : D.IsDivision) (Δ : VirtualDieudonne p κ)
    (hreg : IsRegularRational D t.rational) :
    HasInitialComparison U t Δ Z.X.action Z.X.frobenius := by
  let := D.similitudeSubfieldField t.rational hD
  exact initial_of_bimodule U t hm Δ Z.X.action Z.X.frobenius
    (D.similitudeSubfield t.rational).val Z.ρ ⟨g, Algebra.self_mem_adjoin_singleton _ _⟩
    rfl Z.generator (Z.exists_witt_reference hD Δ hreg)

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
