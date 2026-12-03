import Langlands.Shimura.Unitary.DivisionAllPlacesUniquenessStatement
import Langlands.Shimura.Unitary.DivisionAllPlacesLocalModels
import Langlands.Shimura.Unitary.DivisionAllPlacesIntegralLevels
import Langlands.Automorphic.DivisionMemberGammaExistsReduction
import Langlands.TraceFormula.L2Factorization.FixedVector
import Langlands.TraceFormula.L2Factorization.HeckeClauses
import Langlands.TraceFormula.RestrictedTensor.Archimedean

/-! # The isometric equivalence from matching constituents at all places -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Archimedean Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.TraceFormula.L2Factorization Langlands.TraceFormula.IsotypicTrace
open Langlands.TraceFormula.RestrictedTensor
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Summands

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {hCST : CentralSplitTorusCharacterStatement.{0}} {hG : IsConnectedReductive G}
  {T : Subrepresentation (canonicalL2RightAction F G hCST hG)}

private theorem irreducibleSubmodule (hT : IsClosedIrreducible T) :
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F G centralSplitTorusCharacter hG) T.toSubmodule := by
  refine ⟨hT.2.1, hT.1, fun g _ hx => T.apply_mem_toSubmodule g hx, ?_⟩
  intro W hWT hWc hWinv
  let S : Subrepresentation (canonicalL2RightAction F G hCST hG) := ⟨W, hWinv⟩
  exact hT.2.2 S hWT hWc

private abbrev summandAction
    (T : Subrepresentation (canonicalL2RightAction F G hCST hG)) :
    AdelicGroupPoints F G →* (T.toSubmodule →L[ℂ] T.toSubmodule) :=
  restrictAction (Rb F G hG) T.toSubmodule fun g _ hx => T.apply_mem_toSubmodule g hx

private theorem isTopologicallyIrreducible_summandAction
    (hT : IsClosedIrreducible T) [CompleteSpace T.toSubmodule] :
    IsTopologicallyIrreducible (summandAction T) :=
  ⟨Submodule.nontrivial_iff_ne_bot.mpr hT.1,
    restrictAction_irreducible (Rb F G hG) T.toSubmodule _
      (irreducibleSubmodule hT).2.2.2⟩

private theorem summandAction_inner (g : AdelicGroupPoints F G) (x y : T.toSubmodule) :
    inner ℂ (summandAction T g x) (summandAction T g y) = inner ℂ x y :=
  restrictAction_inner (Rb F G hG) T.toSubmodule _ (inner_Rb F G hG) g x y

private theorem continuous_summandAction (x : T.toSubmodule) :
    Continuous fun g => summandAction T g x :=
  continuous_induced_rng.2 (continuous_Rb F G hG x.val)

end Summands

open AllPlaces
open FiniteAlgebraUnits.PlaceChart

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- **All-place uniqueness for the division group.** -/
theorem divisionAllPlacesUniqueness : DivisionAllPlacesUniquenessStatement := by
  classical
  intro F A _ _ _ _ _ _ _ hcen hdiv
  dsimp only
  intro hCST hG T T' hT hT' hfin hinf
  let G := divisionGroup (E := F) (A := A)
  let : IsSimpleRing A := Langlands.Automorphic.DivisionHeckeClass.isSimpleRing_of_forall_ne_zero_isUnit hdiv
  let : ∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p)) :=
    totallyDisconnectedSpace A
  let : CompleteSpace T.toSubmodule := hT.2.1.completeSpace_coe
  let : CompleteSpace T'.toSubmodule := hT'.2.1.completeSpace_coe
  let π := summandAction T
  let π' := summandAction T'
  have hπ := @summandAction_inner F _ _ G _ _ hCST hG T
  have hπ' := @summandAction_inner F _ _ G _ _ hCST hG T'
  have hπI : IsTopologicallyIrreducible π := isTopologicallyIrreducible_summandAction hT
  have hπ'I : IsTopologicallyIrreducible π' := isTopologicallyIrreducible_summandAction hT'
  obtain ⟨B, U, hUc, hUint, hcharts⟩ := exists_integralSplitLevels (A := A) hcen
  obtain ⟨B₀, x₀, hxP, hx₀, -, hxK⟩ :=
    exists_unramified_vector F G hG T.toSubmodule (irreducibleSubmodule hT) U hUc hUint
  obtain ⟨B₁, y₀, hyP, hy₀, -, hyK⟩ :=
    exists_unramified_vector F G hG T'.toSubmodule (irreducibleSubmodule hT') U hUc hUint
  let x : T.toSubmodule := ⟨x₀, hxP⟩
  let y : T'.toSubmodule := ⟨y₀, hyP⟩
  let S := B ∪ B₀ ∪ B₁
  have houtside {p : Langlands.Global.FinitePlace F} (hp : p ∉ S) :
      p ∉ B ∧ p ∉ B₀ ∧ p ∉ B₁ := by
    simpa only [S, Finset.mem_union, not_or, and_assoc] using hp
  have finiteModels (p : Langlands.Global.FinitePlace F) :
      ∃ (c : PlaceGroupPoints F G (.inr p) → ℂ)
        (D : CoefficientSpace π (ofPlace F G (.inr p)) c)
        (D' : CoefficientSpace π' (ofPlace F G (.inr p)) c),
        p ∉ S → x ∈ D.carrier ∧ y ∈ D'.carrier := by
    obtain ⟨V, ρ, ⟨hρI, hρA, j, hj⟩, ⟨_, _, j', hj'⟩⟩ := hfin p
    let incl := ofPlace F G (.inr p)
    have hsplit := Langlands.TraceFormula.IsotypicTrace.exists_split F G p
    change ρ.IntertwiningMap (linearRepresentation (π.comp incl)) at j
    change ρ.IntertwiningMap (linearRepresentation (π'.comp incl)) at j'
    let b := occurrenceForm (τ := π.comp incl) (fun g => hπ (incl g)) j hj
    let σ := completedAction b
    have hσ := completedAction_inner b
    have hcof := exists_compactOpen_le (F := F) (A := A) p
    have hσI : IsTopologicallyIrreducible σ := completedAction_irreducible b hcof hρA hρI
    obtain ⟨J, hJ⟩ := exists_completionIntertwiner b hσI (π.comp incl) j (fun _ _ => rfl)
    obtain ⟨k, hk⟩ := exists_formPreservingIntertwiner (τ := π'.comp incl) b hcof hρA hρI
      (fun g => hπ' (incl g)) j' hj'
    obtain ⟨J', hJ'⟩ := exists_completionIntertwiner b hσI (π'.comp incl) k hk
    have hspan := span_boundedIntertwiners_eq_top π incl σ hsplit hπI.2 J hJ
    have hspan' := span_boundedIntertwiners_eq_top π' incl σ hsplit hπ'I.2 J' hJ'
    have href :
        ∃ a : b.HilbertCompletion, ‖a‖ = 1 ∧
          (p ∉ S → fixedSubspace (σ.comp (U p).toSubgroup.subtype) ≤ ℂ ∙ a) := by
      by_cases hp : p ∈ S
      · let : Nontrivial b.HilbertCompletion := hσI.1
        obtain ⟨a, ha⟩ := exists_unit_vector b.HilbertCompletion
        exact ⟨a, ha, fun hn => (hn hp).elim⟩
      · obtain ⟨r, s, hs⟩ := hcharts p (houtside hp).1
        let Uₚ := integralOpenSubgroup A p r s
        let ν := localHaar A p r s
        have hj0 : j.toLinearMap ≠ 0 := by
          obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible ρ hρI
          intro hjz
          have he : j.toLinearMap v = j.toLinearMap 0 := by
            simp only [hjz, LinearMap.zero_apply]
          exact hv (hj he)
        have hjeq (g : PlaceGroupPoints F G (.inr p)) (v : V) :
            j (ρ g v) = π (incl g) (j v) :=
          Representation.IntertwiningMap.isIntertwining ρ _ j g v
        have hfix (g : PlaceGroupPoints F G (.inr p)) (hg : g ∈ Uₚ) : αq F G hG p g x₀ = x₀ :=
          hxK p (houtside hp).2.1 g (hs.symm ▸ hg)
        have hline := finrank_fixedVectors_eq_one F G hG T.toSubmodule (irreducibleSubmodule hT)
          p ρ hρA hρI j.toLinearMap hj0 hjeq ν Uₚ (isCompact_integralOpenSubgroup A p r s)
          (integralSplitCorner_comm p r s) x₀ hxP hx₀ hfix
        have hUₚ : U p = Uₚ := hs
        rw [← hUₚ] at hline
        obtain ⟨a, ha, hline'⟩ := exists_completedReference b hcof hρA (U p) hline
        exact ⟨a, ha, fun _ => hline'⟩
    obtain ⟨a, ha, haK⟩ := href
    let D := coefficientSpaceOfOccurrence π incl σ hπ hσ hσI a ha hspan
    let D' := coefficientSpaceOfOccurrence π' incl σ hπ' hσ hσI a ha hspan'
    refine ⟨fun g => inner ℂ a (σ g a), D, D', fun hp => ⟨?_, ?_⟩⟩
    · apply fixedSubspace_le_evaluationSpace σ (π.comp incl) a hσ (fun g => hπ (incl g))
        hσI ha hspan (U p).toSubgroup (haK hp)
      intro k
      apply Subtype.ext
      exact hxK p (houtside hp).2.1 k k.property
    · apply fixedSubspace_le_evaluationSpace σ (π'.comp incl) a hσ (fun g => hπ' (incl g))
        hσI ha hspan' (U p).toSubgroup (haK hp)
      intro k
      apply Subtype.ext
      exact hyK p (houtside hp).2.2 k k.property
  choose cf Df Df' hDf using finiteModels
  obtain ⟨H, _, _, _, σ, hσI, j, j', hj, hj'⟩ := hinf
  obtain ⟨ci, ⟨Di, Di'⟩⟩ := exists_infiniteCoefficientSpaces π π' (ofInfinite F G).toMonoidHom σ
    hπ hπ' hπI hπ'I exists_ofInfinite_split hσI j hj j' hj'
  let c : ∀ i, LocalFactor F G i → ℂ
    | none => ci
    | some p => cf p
  let D : ∀ i, CoefficientSpace π (localInsertion F G i) (c i)
    | none => Di
    | some p => Df p
  let D' : ∀ i, CoefficientSpace π' (localInsertion F G i) (c i)
    | none => Di'
    | some p => Df' p
  let S' := insert none (S.image some)
  have hxD : ∃ x : T.toSubmodule, x ≠ 0 ∧ ∀ i ∉ S', x ∈ (D i).carrier := by
    refine ⟨x, fun hx => hx₀ (congrArg Subtype.val hx), ?_⟩
    intro i hi
    cases i with
    | none => exact (hi (Finset.mem_insert_self _ _)).elim
    | some p =>
        exact (hDf p (fun hp => hi (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))).1
  have hyD : ∃ y : T'.toSubmodule, y ≠ 0 ∧ ∀ i ∉ S', y ∈ (D' i).carrier := by
    refine ⟨y, fun hy => hy₀ (congrArg Subtype.val hy), ?_⟩
    intro i hi
    cases i with
    | none => exact (hi (Finset.mem_insert_self _ _)).elim
    | some p =>
        exact (hDf p (fun hp => hi (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))).2
  obtain ⟨e, he⟩ := isometricEquiv_of_adelicCoefficientSpaces F G π c D π' D'
    (fun g => (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hπ g))
    (fun g => (LinearMap.norm_map_iff_inner_map_map (π' g)).mpr (hπ' g))
    hπI hπ'I continuous_summandAction continuous_summandAction S' hxD hyD
  exact ⟨Representation.Equiv.mk e.toLinearEquiv (fun g => LinearMap.ext (he g)), e.isometry⟩

end Langlands.Shimura.HarrisClozel
