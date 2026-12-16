import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviParameters
import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviCharacter
import Langlands.Covering.KazhdanPatterson.KPRankTwoInducedAction
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

variable {F : Type} [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
local notation "Λ" => ComplexCharacterParameter F P
local notation "D" => AdelicGroupPoints F M
local notation "Line" => (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Automorphic.GroupSchemeFunctions
local notation "u" => StandardParabolicFamily.iU (family F 2) J
local notation "H" => AdelicGroupPoints F G
variable (V : Finset (FinitePlace F))
local notation "W" => {v // v ∉ V}

/-- The pair of local parameters at each place outside the finite set,
for the twist of the specified adelic character of the standard Levi. -/
def outsideParameters (χ : D →* ℂˣ) (lam : Λ) : W → Pair :=
  fun w => borelParameters (padicField w.val) (leviPlaceCharacters χ lam w.val)

theorem IsInducingCharacter.hasOutsideType {K : Subgroup H} (hK : IsIwasawaCompact p K)
    {φ : H → ℂ} {χ : D →* ℂˣ} (h : IsInducingCharacter p l φ χ)
    (hv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p u l) φ) (lam : Λ) :
    HasOutsideType V (outsideParameters V χ lam) (hK.parameterTwist φ lam) := by
  intro w
  refine ⟨leviPlaceCharacters χ lam w.val, rfl, fun b g => ?_⟩
  obtain ⟨a,ha,he⟩ := borelPlace_factor w.val b
  rw [he, leviPlaceCharacters_multiplier,
    h.twist_unipotent_mul hK (((family F 2).isUnipotentRadical J).1.isUnipotent) hv lam ha]

/-- All the local Borel laws of an inducing eigenform, with the parameters
on a unitary line at each outside place. -/
theorem LeviEigenform.exists_outsideParameters {K : Subgroup H} (hK : IsIwasawaCompact p K)
    (er : Line) {φ : H → ℂ} (he : LeviEigenform p l φ)
    (hs : IsSplitComponentEquivariant p l φ)
    (hv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p u l) φ) :
    ∃ z : ℝ → W → Pair, (∀ w, UnitaryLine (fun t => z t w)) ∧ ∀ t : ℝ,
      HasOutsideType V (z t) (hK.parameterTwist φ (imaginaryParameter F P (er (fun _ => t)).val)) := by
  obtain ⟨χ,hχ⟩ := he.inducingCharacter ((family F 2).isCompatible J).levi.isConnectedReductive hs hv
  exact ⟨fun t => outsideParameters V χ (imaginaryParameter F P (er (fun _ => t)).val),
    fun w => unitaryLine_leviPlaceCharacters er hχ.2.1 w.val,
    fun _ => hχ.hasOutsideType V hK hv _⟩

/-- Simultaneous choice of lines for any family of square-integrable
inducing forms in the Levi eigenbasis. -/
theorem exists_outsideParameters {K : Subgroup H} (hK : IsIwasawaCompact p K) (er : Line)
    {N d : ℕ} {rho : MatrixRepresentation G (Fin N)} {hs : SmoothOfRelativeDimension d (G).X.hom}
    {hc : AdelicDifferentialCommutator F G hs} {Ix : Type} {φ : Ix → H → ℂ}
    (hφ : ∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p u l (φ j))
    (he : ∀ j, LeviEigenform p l (φ j)) :
    ∃ z : Ix → ℝ → W → Pair, (∀ j w, UnitaryLine (fun t => z j t w)) ∧ ∀ j (t : ℝ),
      HasOutsideType V (z j t) (hK.parameterTwist (φ j) (imaginaryParameter F P (er (fun _ => t)).val)) := by
  choose z hz h using fun j => (he j).exists_outsideParameters V hK er (hφ j).2.1 (hφ j).1.1
  exact ⟨z,hz,h⟩

end Langlands.KazhdanPatterson.RankTwoMoments
