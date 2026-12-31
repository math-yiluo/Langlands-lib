import Langlands.Representation.CuspidalInduction.RootMotion
import Langlands.Geometry.Building.KPMoyPrasadDeeperNormalBasis

/-! Strict Moy-Prasad groups at every depth. Separate the
group-theoretic passage to a directed union from the topological
characterization in the deeper-basis theorem. -/
noncomputable section
namespace CuspidalInduction
open Langlands Langlands.BruhatTits.SpecialCompact Filter Topology
open scoped NNReal
universe u
variable {G : Type u} [Group G] {K J : Subgroup G} {a : G}

theorem MovesGroup.of_subgroupOf (le : J ≤ K) (norm : (J.subgroupOf K).Normal)
    (ha : a ∈ K) : MovesGroup a J J := by
  have fw : ∀ g ∈ K, ∀ j ∈ J, g*j*g⁻¹ ∈ J := by
    intro g hg j hj
    exact norm.conj_mem ⟨j,le hj⟩ hj ⟨g,hg⟩
  intro j
  exact ⟨fw _ ha j,fun h => by simpa [mul_assoc] using fw _ (K.inv_mem ha) _ h⟩

namespace Levels
variable (F : ℝ≥0 → Subgroup G) (anti : Antitone F)

def strict (r : ℝ≥0) := ⨆ s > r, F s

theorem deeper {s r : ℝ≥0} (lt : r < s) : F s ≤ strict F r := le_iSup₂_of_le _ lt le_rfl

include anti in
theorem mem (r : ℝ≥0) (a : G) : a ∈ strict F r ↔ ∃ t > r, a ∈ F t := by
  have eq : strict F r = ⨆ s : Set.Ioi r, F s := by rw [iSup_subtype];rfl
  rw [eq,Subgroup.mem_iSup_of_directed]
  · exact ⟨fun ⟨s,hs⟩ => ⟨s,s.property,hs⟩,fun ⟨s,h,hs⟩ => ⟨⟨s,h⟩,hs⟩⟩
  intro s t
  exact ⟨min s t,anti (min_le_left _ _),anti (min_le_right _ _)⟩

include anti in
theorem below (r : ℝ≥0) : strict F r ≤ F r := iSup₂_le fun _ h => anti h.le

variable [TopologicalSpace G]
    (basis : ∀ r : ℝ≥0, CompactOpenNormalBasis K (Set.range fun s : Set.Ioi r => F s))
include anti basis

theorem moves (r : ℝ≥0) (ha : a ∈ K) : MovesGroup a (strict F r) (strict F r) := by
  intro j
  rw [mem F anti,mem F anti]
  apply exists_congr
  intro s
  apply and_congr_right
  intro lt
  obtain ⟨le,norm,_⟩ := (basis r).1 (F s) ⟨⟨s,lt⟩,rfl⟩
  exact MovesGroup.of_subgroupOf le norm ha _

theorem neighbourhoods :
    (𝓝 (1 : G)).HasBasis (fun _ : ℝ≥0 => True) (fun r => (strict F r : Set G)) := by
  constructor
  intro T
  constructor
  · intro h
    obtain ⟨_,⟨s,rfl⟩,sub⟩ := (basis 0).2.mem_iff.mp h
    exact ⟨s, trivial,Set.Subset.trans (show (strict F s : Set G) ⊆ F s from below F anti _) sub⟩
  rintro ⟨r,_,sub⟩
  obtain ⟨s,lt⟩ := exists_gt r
  exact (basis r).2.mem_iff.mpr ⟨F s,⟨⟨s,lt⟩,rfl⟩,Set.Subset.trans
    (show (F s : Set G) ⊆ strict F r from deeper F lt) sub⟩

omit anti in
theorem compact (r : ℝ≥0) (plateau : ∃ s > r, F s = strict F r) :
    IsCompact (strict F r : Set G) := by
  obtain ⟨s,lt,e⟩ := plateau
  exact (basis r).1 _ ⟨⟨s,lt⟩,e⟩ |>.2.2.2

omit anti in
theorem isOpen [SeparatelyContinuousMul G] (r : ℝ≥0) :
    IsOpen (strict F r : Set G) := by
  obtain ⟨s,lt⟩ := exists_gt r
  exact Subgroup.isOpen_mono (deeper F lt) ((basis r).1 (F s) ⟨⟨s,lt⟩,rfl⟩).2.2.1

end Levels
end CuspidalInduction
