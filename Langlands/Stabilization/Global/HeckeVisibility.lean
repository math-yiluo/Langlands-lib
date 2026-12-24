import Langlands.Stabilization.Global.HeckePartition
import Langlands.Stabilization.Ordinary.Spectral.LevelCoverage
import Langlands.TraceFormula.Ordinary.OutsideLabel
import Langlands.TraceFormula.TwistedDiscrete.IsotypicDecompositionProof

/-! # Visibility in the filtration by outside fixed vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]

section Outside
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))

theorem outside_antitone : Antitone (outside (G := G) L) := by
  intro S T h x hx
  refine ⟨hx.1, fun p hp => hx.2.1 p (h hp), fun p _ => ?_⟩
  by_cases hp : p ∈ T
  · rw [hx.2.1 p hp]
    exact (L p).one_mem
  · exact hx.2.2 p hp

/-- Compactness at one level suffices for the outside subgroups to shrink into
any prescribed open neighborhood of the identity. -/
theorem eventually_outside_subset {V : Finset (FinitePlace F)}
    (hc : IsCompact (outside (G := G) L V : Set (AdelicGroupPoints F G)))
    {U : Set (AdelicGroupPoints F G)} (hu : IsOpen U) (h1 : 1 ∈ U) :
    ∀ᶠ S in atTop, (outside (G := G) L S : Set (AdelicGroupPoints F G)) ⊆ U := by
  obtain ⟨W, hw⟩ := eventually_atTop.1 (Ordinary.Spectral.eventually_away_mem hc hu h1)
  filter_upwards [eventually_ge_atTop V, eventually_ge_atTop W.toRight] with S hV hW x hx
  apply hw (Finset.univ.disjSum S) (Finset.subset_disjSum.mpr ⟨Finset.subset_univ _, hW⟩)
    x (outside_antitone (G := G) L hV hx)
  rw [Langlands.TraceFormula.Ordinary.awaySubgroup_eq_awayPoints]
  exact outside_le_awayPoints F G L S hx

end Outside

namespace HeckeDiscrete
variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X)

local notation "H" => Lp ℂ 2 (canonicalMeasure F X.G)
local notation "R" => canonicalL2RightAction F X.G centralSplitTorusCharacter D.reductive

/-- The outside fixed subspaces of `W`, indexed by the excluded finite places. -/
def outsideFixed (W : Submodule ℂ H) (S : Finset (FinitePlace F)) : Submodule ℂ H :=
  fixedIn R W (outside (G := X.G) X.U.K S : Set (AdelicGroupPoints F X.G))

theorem outsideFixed_mono (W : Submodule ℂ H) : Monotone (D.outsideFixed W) := by
  intro S T h x hx
  exact ⟨hx.1, fun k hk => hx.2 k (outside_antitone (G := X.G) X.U.K h hk)⟩

include D in
theorem eventually_finite_mem {L : Subgroup (FiniteAdelicGroupPoints F X.G)}
    (hL : IsOpen (L : Set (FiniteAdelicGroupPoints F X.G))) :
    ∀ᶠ S in atTop, ∀ k ∈ outside (G := X.G) X.U.K S, finite F X.G k ∈ L := by
  have hc : IsCompact (outside (G := X.G) X.U.K X.V : Set (AdelicGroupPoints F X.G)) := by
    rw [← (D.level X.V le_rfl).level]
    exact (D.level X.V le_rfl).K.isCompact.image continuous_subtype_val
  exact eventually_outside_subset X.U.K hc (hL.preimage (finite F X.G).continuous)
    (show finite F X.G 1 ∈ L by rw [map_one]; exact L.one_mem)

/-- For any initial set `V`, the union of the fixed subspaces above `V` is dense in `W`. -/
theorem closure_iUnion_outsideFixed (V : Finset (FinitePlace F)) {W : Submodule ℂ H}
    (hc : IsClosed (W : Set H)) (hi : ∀ g, ∀ x ∈ W, R g x ∈ W) :
    closure (⋃ S : Finset (FinitePlace F), ⋃ (_ : V ⊆ S), (D.outsideFixed W S : Set H)) =
      (W : Set H) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.iUnion_subset fun _ => Set.iUnion_subset fun _ _ hx => hx.1) hc
  intro x hx
  refine closure_mono ?_ (mem_closure_finiteLevel D.reductive hc hi hx)
  rintro w ⟨hw, L, hL, hfix⟩
  obtain ⟨S, hV, hS⟩ := ((eventually_ge_atTop V).and (D.eventually_finite_mem hL)).exists
  refine Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨hV, hw, fun k hk => ?_⟩⟩
  have he : ofFinite F X.G (finite F X.G k) = k := by
    rw [ofFinite_eq_pair, ← hk.1, pair_projections]
  exact he ▸ hfix _ (hS k hk)

theorem visible_mono {S T : Finset (FinitePlace F)} (h : S ⊆ T) {E : D.Parts}
    (hv : D.Visible S E) : D.Visible T E :=
  ne_bot_of_le_ne_bot hv (D.outsideFixed_mono E.val h)

/-- Every isotypic part has nonzero outside fixed vectors at all sufficiently large levels. -/
theorem eventually_visible (E : D.Parts) : ∀ᶠ S in atTop, D.Visible S E := by
  obtain ⟨W, hW, he⟩ := E.property
  have hc : IsClosed (E.val : Set H) := by
    rw [← he]
    exact isClosed_closure
  have hn : E.val ≠ ⊥ := by
    rw [← he]
    exact ne_bot_of_le_ne_bot hW.2.1 (le_isotypicPart (norm_canonicalL2RightAction D.reductive) hW)
  have hd := D.closure_iUnion_outsideFixed X.V hc (SelectedTrace.invariant_part E)
  suffices ∃ S, D.Visible S E by
    obtain ⟨S, hS⟩ := this
    exact (eventually_ge_atTop S).mono fun _ h => D.visible_mono h hS
  by_contra! hn'
  apply hn
  apply bot_unique
  change (E.val : Set H) ⊆ ((⊥ : Submodule ℂ H) : Set H)
  rw [← hd]
  apply closure_minimal _ (by rw [Submodule.bot_coe]; exact isClosed_singleton)
  refine Set.iUnion_subset fun S => Set.iUnion_subset fun _ => ?_
  have hz : D.outsideFixed E.val S = ⊥ := not_ne_iff.mp (hn' S)
  rw [hz]

end HeckeDiscrete
end Langlands.Stabilization.Global
