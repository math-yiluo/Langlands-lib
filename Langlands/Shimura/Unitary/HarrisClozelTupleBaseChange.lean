import Langlands.Shimura.Unitary.HarrisClozelTupleCharacters

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.Automorphic
open FiniteAlgebraUnits.PlaceChart Langlands.Unramified Langlands.Correspondence
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData FiniteUnitary

section Split
variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {w : Global.FinitePlace F} {r : ℕ}
  (s : CompletedAlgebra F A w ≃ₐ[FiniteCompletion F w]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F w))
  (m : Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))) [m.IsHaarMeasure]

local notation "G" => PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)
local notation "P" => CompletionPadic.padicField w
local notation "e" => matrixMulEquiv A w r s
local notation "J" => integralOpenSubgroup A w r s
local notation "hc" => isCompact_integralOpenSubgroup A w r s
local notation "C" => HeckeAlgebra.Corner m J hc
local notation "H" => LevelHeckeAlgebra ℚ (sphericalSubgroup P r)

/-- Read the character of the division group in a split matrix chart. -/
def splitCharacter (χ : C →ₐ[ℂ] ℂ) : H →+* ℂ :=
  chartCharacter e J hc (mem_integralOpenSubgroup_iff A w r s) m χ

theorem splitCharacter_injective : Function.Injective (splitCharacter s m) :=
  chartCharacter_injective e J hc (mem_integralOpenSubgroup_iff A w r s) m

theorem splitCharacter_inv (χ : C →ₐ[ℂ] ℂ) (hχ : ∀ a, χ (star a) = starRingEnd ℂ (χ a))
    (a : H) : splitCharacter s m χ (invertSpherical P a) =
      starRingEnd ℂ (splitCharacter s m χ a) := by
  let _ := (P).canonicalGeneralLinearTopology (r + 1)
  let _ := (P).canonicalGeneralLinearTopologicalGroup (r + 1)
  exact chartCharacter_inv e J hc m
    ⟨sphericalOpenSubgroup P r, sphericalOpenSubgroup_isCompact P r⟩
    (mem_integralOpenSubgroup_iff A w r s) χ hχ a

theorem splitCharacter_integrated (χ : C →ₐ[ℂ] ℂ) {Y : ModuleCat ℂ}
    (ρ : Representation ℂ G Y) (hρ : IsSmooth ρ)
    (hχ : ∀ (f : C) (x : fixedVectors ρ (J).toSubgroup),
      cornerAction m ρ hρ J hc f x = χ f • x) (i : Fin (r + 2)) :
    integratedAction m ρ hρ (splitStandardTest s i) =
      splitCharacter s m χ (rationalStandardHecke P r i) •
        integratedAction m ρ hρ (splitStandardTest s 0) := by
  have hi : splitStandardTest s i = rationalTest J hc
      (levelPullback e (mem_integralOpenSubgroup_iff A w r s) (rationalStandardHecke P r i)) := by
    apply Subtype.ext
    funext g
    exact (rationalStandardHecke_apply P r i (e g)).symm
  have h0 : splitStandardTest s 0 = TestFunction.subgroupIndicator J hc := by
    apply Subtype.ext
    funext g
    exact splitStandard_zero s g
  rw [hi, h0]
  exact chartCharacter_integrated e J hc (mem_integralOpenSubgroup_iff A w r s) m χ ρ hρ hχ _
end Split

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {p r : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E F A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (B : UnitarySphericalBaseChange c)
  {V : ModuleCat ℂ} (τ : Representation ℂ (UnitaryPoints p D) V)
  (hτ : IsSmooth τ) (mU : Measure (UnitaryPoints p D)) [mU.IsHaarMeasure]

local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove F P
local notation "J[" w "]" => integralOpenSubgroup A (w : W).1 r (c.charts w)
local notation "hc[" w "]" => isCompact_integralOpenSubgroup A (w : W).1 r (c.charts w)
local notation "CU" => HeckeAlgebra.Corner mU (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c)
variable [FiniteDimensional F A]
  {Y : FinitePlacesAbove F (rationalPrimePlace p) → ModuleCat ℂ}
  (ρ : ∀ w : FinitePlacesAbove F (rationalPrimePlace p),
    Representation ℂ (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w.1)) (Y w))
  (hρ : ∀ w, IsSmooth (ρ w))
  (mD : ∀ w : FinitePlacesAbove F (rationalPrimePlace p),
    Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w.1)))
  [∀ w, (mD w).IsHaarMeasure]
attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

variable (π : ∀ w : FinitePlacesAbove F (rationalPrimePlace p), LocalRealization F (r + 1) w.1)

local notation "CD[" w "]" => HeckeAlgebra.Corner (mD w) J[w] hc[w]

/-- Equality of the unitary and division tuple characters implies unramified base
change for the split local realizations, provided both levels have fixed vectors. -/
theorem isUnramifiedBaseChange_of_tuple_eq (ψ : CU →ₐ[ℂ] ℂ)
    (χ : ∀ w : W, CD[w] →ₐ[ℂ] ℂ)
    (hψ : ∀ (f : CU) (x : fixedVectors τ (unitaryLevel c)),
      cornerAction mU τ hτ (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c) f x = ψ f • x)
    (hχ : ∀ (w : W) (f : CD[w]) (x : fixedVectors (ρ w) (J[w]).toSubgroup),
      cornerAction (mD w) (ρ w) (hρ w) J[w] hc[w] f x = χ w f • x)
    (he : transferredTupleCharacter c B mU ψ =
      tupleCharacter (fun w : W => splitCharacter (c.charts w) (mD w) (χ w)))
    (hunr : IsUnramifiedAt P F) (hirr : τ.IsIrreducible) (hadm : IsAdmissible τ)
    (hU : fixedVectors τ (unitaryLevel c) ≠ ⊥)
    (hD : ∀ w : W, fixedVectors (ρ w) (J[w]).toSubgroup ≠ ⊥)
    (hπ : ∀ w : W, IsSplitLocalTransfer (A := A) w.1
      (ModuleCat.of ℂ (π w).Space) (π w).representation (Y w) (ρ w)) :
    IsUnramifiedBaseChange c τ π := by
  apply (isUnramifiedBaseChange_iff_integrated c B τ hτ mU ρ hρ mD π hπ hunr hirr hadm).mpr
  refine ⟨hU, hD, fun w i => ⟨_, transferCharacter_integrated c B mU τ hτ ψ hψ w i, ?_⟩⟩
  rw [standard_value_of_tuple_eq _ c B mU ψ he w i]
  exact splitCharacter_integrated (c.charts w) (mD w) (χ w) (ρ w) (hρ w) (hχ w) i

end Langlands.Shimura.HarrisClozel
