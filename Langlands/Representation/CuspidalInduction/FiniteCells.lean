import Langlands.Representation.CuspidalInduction.Patches
import Langlands.Representation.CuspidalInduction.Discrete

/-! From compact orbit representatives for points to finite orbit
representatives for cells. The terminal locus is locally finite pointwise. -/
noncomputable section
namespace CuspidalInduction
open Langlands Langlands.Topology.Polyhedral
universe u v w a b
variable {G : Type u} [Group G] {X : Type v} [PartialOrder X]
    {T : Type w} [TopologicalSpace T]
    {E : Type a} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {cell : T → X} {line : T → T → ℝ → T}

def FiniteCells (cell : T → X) : Prop := LocallyFinite fun p : X => {t | cell t = p}

omit [PartialOrder X] in
theorem FiniteCells.orbits [MulAction G T] [MulAction G X]
    (localFin : FiniteCells cell) (onto : Function.Surjective cell)
    (eq : ∀ (g : G) t, cell (g • t) = g • cell t)
    (D : Set T) (compact : IsCompact D) (meets : ∀ t : T, ∃ g : G, g • t ∈ D) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ i : s, ∃ g : G, g • i.val = x := by
  let s : Set X := {p | ({t | cell t = p} ∩ D).Nonempty}
  refine ⟨s,LocallyFinite.finite_nonempty_inter_compact localFin compact,?_⟩
  intro x
  obtain ⟨t,rfl⟩ := onto x
  obtain ⟨g,hg⟩ := meets t
  exact ⟨⟨cell (g • t),g • t,rfl,hg⟩,g⁻¹,by change g⁻¹ • cell (g • t) = cell t; rw [eq,inv_smul_smul]⟩

theorem minimal_singleton {K : Langlands.Topology.Polyhedral.Complex E}
    (F : K.Face) (hm : IsMin F) : F.val.Subsingleton := by
  obtain ⟨x,hx⟩ := F.compact.extremePoints_nonempty F.nonempty
  have ha : ({x} : Set E) ∈ K.cells := K.mem_of_extreme F (Set.singleton_nonempty x)
    (convex_singleton x) (isExtreme_singleton.mpr hx)
  let H : K.Face := ⟨{x},ha⟩
  have eq : F = H := le_antisymm (hm (show H ≤ F from Set.singleton_subset_iff.mpr hx.1))
    (Set.singleton_subset_iff.mpr hx.1)
  rw [eq]
  exact Set.subsingleton_singleton

namespace Patches
variable (A : Patches cell line E)

/-- Local charts include the whole closed face they describe. -/
def Whole : Prop :=
  ∀ M ∈ A.pieces, ∀ C : M.K.Face, ∀ t, cell t = M.label C → ∃ v ∈ C.region, M.f v = t

omit [TopologicalSpace T] in
theorem vertex (whole : A.Whole) {p : X} (hp : IsMin p) : {t | cell t = p}.Subsingleton := by
  obtain ⟨M,hM,⟨F,rfl⟩,-⟩ := A.together p p
  have hs := minimal_singleton F (fun D h =>
    M.label.le_iff_le.mp (hp (M.label.monotone h)))
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := whole M hM F x hx
  obtain ⟨v,hv,rfl⟩ := whole M hM F y hy
  exact congrArg M.f (hs (F.region_subset hu) (F.region_subset hv))

end Patches
end CuspidalInduction
