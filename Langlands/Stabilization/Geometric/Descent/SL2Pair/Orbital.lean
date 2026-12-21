import Langlands.Stabilization.Geometric.Descent.SL2Pair.Global
import Langlands.Stabilization.Geometric.Descent.RationalClasses
import Langlands.Stabilization.Geometric.Descent.RationalOrbit
import Langlands.Stabilization.Geometric.Descent.TrivialSplitComponent
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport

/-! # The orbital basis element of the quarter turn and shear -/

noncomputable section

universe u

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

section Field

variable (F K : Type u) [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]

theorem localization_onPoints (x : rationalPoints (group F)) :
    (componentLocalization F K).onPoints x = changeSection F K x := by
  change rationalPoints.map (changeIso F K).hom (rationalExtend F K (group F) x) = _
  rw [rationalExtend_eq_baseChangeSectionHom]
  rfl

theorem gamma_jordan (hj : JordanStatement.{u}) :
    (component F).HasSemisimplePart (gamma F) (c F) := by
  obtain ⟨_, hmul, hcomm, _, _, hs, _, hu, _⟩ := hj F
  exact ⟨((component F).semisimple_iff _).mpr hs, u F, fun n => hu (Fin n), hcomm, hmul.symm⟩

theorem gamma_not_semisimple (hj : JordanStatement.{u}) :
    ¬ (component F).Semisimple (gamma F) := by
  rw [Component.semisimple_iff]
  exact (hj F).2.2.2.2.2.2.2.2

theorem gamma_jordan_local (hj : JordanStatement.{u}) :
    (component K).HasSemisimplePart ((componentLocalization F K).onPoints (gamma F))
      ((componentLocalization F K).onPoints (c F)) := by
  rw [localization_onPoints, localization_onPoints, changeSection_gamma, changeSection_c]
  exact gamma_jordan K hj

end Field

section Global

variable (F : Type u) [Field F] [NumberField F] (h : Hilbert90Statement.{u})
    (hr : RestrictedProductStatement.{u}) (S : Finset (Place F))

theorem placeComparison_localSection (v : FinitePlace F) (x : rationalPoints (group F)) :
    placeComparison F (.inr v) (localSection x (.inr v)) =
      (componentLocalization F (AtPlace F (.inr v))).onPoints x := by
  rw [localSection_finite, ← baseChangeCoeffEquiv_rationalExtend]
  change isoPointsEquiv (changeIso F (FiniteCompletion F v)) _
    ((baseChangeCoeffEquiv F (FiniteCompletion F v) (group F)).symm
      ((baseChangeCoeffEquiv F (FiniteCompletion F v) (group F)) _)) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem boundedOutside_of_mem_splitLevels (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (x : rationalPoints (group F)) (hx : ∀ v, localSection x v ∈ splitLevels F v) :
    (globalGroup F h hr).BoundedOutside S () x := by
  rintro (w | v) hv
  · exact (hv (hS w)).elim
  · refine ⟨localLevel F v, (localLevel_compactOpen F v).1, ?_⟩
    have hm := (placeComparison_mem F v _).mpr (hx (.inr v))
    rw [placeComparison_localSection] at hm
    exact hm

/-- The pair of rational sections with the local conditions for the orbital basis. -/
def gammaOrbit (hj : JordanStatement.{u}) (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S) :
    RationalOrbit (TrivialQuotient.globalCharacter (globalGroup F h hr)) S where
  arch := hS
  i := ()
  x := gamma F
  s := c F
  jordan := gamma_jordan F hj
  atPlaces v := gamma_jordan_local F (AtPlace F v.val) hj
  bounded := boundedOutside_of_mem_splitLevels F h hr S hS _ (gamma_mem_splitLevels F)
  boundedSS := boundedOutside_of_mem_splitLevels F h hr S hS _ (c_mem_splitLevels F)
  stabilizer := by
    intro z _
    rw [TrivialQuotient.globalCharacter_onPlaces]
    rfl

end Global

theorem component_elliptic_c (hj : JordanStatement.{0}) (hc : CentralizerStatement) :
    (component ℚ).Elliptic (c ℚ) := by
  have hG := (component ℚ).reductive
  obtain ⟨e, _⟩ := (hc.2.2.2.2.2 hG).2.1
  exact TrivialQuotient.elliptic_of_isElliptic (component ℚ)
    (TrivialQuotient.trivial_central_cocharacters (hj ℚ).1) (c ℚ) (gamma_jordan ℚ hj).1
    (elliptic_c hG hc) (IsConnectedReductive.of_iso e hc.2.2.1)

variable (h : Hilbert90Statement.{0}) (hr : RestrictedProductStatement.{0})
    (S : Finset (Place ℚ)) (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)

/-- The orbital index of the rational product with its prescribed central character. -/
def quarterTurnOrbit : RationalOrbit (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S :=
  gammaOrbit ℚ h hr S hj (fun w => hS (infinite_mem_essentialPlaces ℚ w))

variable {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)

theorem orbital_mem_Γell (hc : CentralizerStatement) :
    D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass ∈ D.Γell :=
  (quarterTurnOrbit h hr S hj hS).mem_Γell D (component_elliptic_c hj hc)

end Langlands.Stabilization.Geometric.Descent.SL2Pair
