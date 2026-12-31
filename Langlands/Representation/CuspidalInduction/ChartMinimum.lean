import Langlands.Representation.CuspidalInduction.UniformizerPeriod
import Langlands.Representation.CuspidalInduction.Levels
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! Compactness at a strict level supplies a right plateau in a single
apartment. The full comparison in the building only uses conjugacy. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology

theorem Levels.plateau {H : Type*} [Group H] [TopologicalSpace H]
    (L : ℝ≥0 → Subgroup H) (anti : Antitone L) (r : ℝ≥0)
    (cp : IsCompact (strict L r : Set H)) (op : ∀ s > r, IsOpen (L s : Set H)) :
    ∃ t > r, ∀ s, r < s → s ≤ t → L s = strict L r := by
  let U : Set.Ioi r → Set H := fun s => L s
  have cover : (strict L r : Set H) ⊆ ⋃ s, U s := by
    intro g hg
    obtain ⟨s,lt,hs⟩ := (mem L anti r g).mp hg
    exact Set.mem_iUnion.mpr ⟨⟨s,lt⟩,hs⟩
  have dir : Directed (· ⊆ ·) U := fun a b =>
    ⟨min a b,anti (min_le_left _ _),anti (min_le_right _ _)⟩
  obtain ⟨t,ht⟩ := cp.elim_directed_cover U (fun s => op s s.property) cover dir
  exact ⟨t,t.property,fun s lt le =>
    le_antisymm (deeper L lt) (le_trans (show strict L r ≤ L t from ht) (anti le))⟩

universe u v k
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} (Z : P.CentralizerFiltration)
    {κ : Type k} [Field κ] {V : Type v} [AddCommGroup V] [Module κ V] [Nontrivial V]

theorem chart_minimum (K : P.ReducedBuilding → ℝ≥0 → Subgroup (rationalPoints G))
    (chart : ∀ x r, K (P.apartmentMap x) r = Z.moyPrasadPlus x r)
    (conj : ∀ g x r, MovesGroup g (K x r) (K (g • x) r))
    (π : Representation κ (rationalPoints G) V) :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    (∀ x, (𝓝 (1 : rationalPoints G)).HasBasis (fun _ : ℝ≥0 => True)
      (fun s => (K x s : Set (rationalPoints G)))) →
    (∀ x r, IsCompact (Z.moyPrasadPlus x r : Set (rationalPoints G))) →
    IsSmooth π → IsLeast (depths π K) (depth π K) := by
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  intro basis cp sm
  let _ := relative_roots_finite P
  obtain ⟨I,fi,⟨b⟩⟩ := lattice_basis P
  refine kp_depth (P := P) b (Classical.arbitrary P.Apartment) Z K chart
    (fun g x r => (conj g x r).eq_map.symm)
    (fun m => ⟨_,lattice_translation P m⟩) ?_ π basis sm
  intro x r
  rw [chart]
  apply Levels.plateau _ (Z.moyPrasad_antitone x) r (cp x r)
  intro s _
  let _ : Smooth G.X.hom := P.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  apply Subgroup.isOpen_of_mem_nhds
  apply (basis (P.apartmentMap x)).mem_iff.mpr
  exact ⟨s,trivial,by rw [chart];exact Z.moyPrasadPlus_le x s⟩

end CuspidalInduction
