import Langlands.Representation.CuspidalInduction.Opening
/-! Lowering on a full-dimensional cut. The unchanged ordered averages,
rather than equality of the two ambient groups, control the term. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w a d
variable {G : Type u} [Group G] {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}

/-- The strict filtration just below s is the weak filtration at s. -/
theorem strict_left (J K : ℝ≥0 → Subgroup G) (anti : Antitone J)
    (mem : ∀ r g, g ∈ K r ↔ ∃ t > r, g ∈ J t)
    {s : ℝ≥0} (left : ∃ r < s, ∀ t, r < t → t ≤ s → J t = J s) :
    ∃ r < s, ∀ t, r < t → t < s → K t = J s := by
  obtain ⟨r,hr,hl⟩ := left
  refine ⟨r,hr,fun t ht ts => ?_⟩
  ext g
  rw [mem]
  constructor
  · rintro ⟨u,tu,hu⟩
    rcases le_total u s with us|su
    · rwa [hl u (ht.trans tu) us] at hu
    · exact anti su hu
  exact fun h => ⟨s,ts,h⟩

theorem Factors.unchanged {D F : Factors π}
    (u : D.U.H = F.U.H) (q : D.Q.H = F.Q.H) (W : Submodule κ V) :
    D.survives W ↔ F.survives W := by
  unfold survives
  rw [OrbitGroup.same u,OrbitGroup.same q]

namespace CutStep
variable [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {X : Type a} {I : Type d} {b : ℝ≥0} (A : CutStep π T X I b)

theorem lowering {x : T} {s : ℝ≥0} (i : A.incident x)
    (hit : (A.pair x s i.val).survives (A.R (A.top i.val)).range)
    {H : Subgroup G}
    (weak : ∃ r < s, ∀ t, r < t → t < s → A.K x t = H)
    (u : A.U i.val ⊓ H ≤ A.K x s)
    (q : A.Q i.val ⊓ H ≤ A.K x s) :
    ∃ r < s, ∀ t, r < t → t < s → A.value x t ≠ ⊥ := by
  obtain ⟨r,hr,hl⟩ := weak
  refine ⟨r,hr,fun t ht ts => (A.test x t).mpr ⟨i,?_⟩⟩
  have same (R : Subgroup G) (le : R ⊓ H ≤ A.K x s) : R ⊓ A.K x t = R ⊓ A.K x s := by
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ (A.anti x ts.le))
    rwa [hl t ht ts]
  exact (Factors.unchanged (D := A.pair x t i.val) (F := A.pair x s i.val)
    (same _ u) (same _ q) _).mpr hit

/-- It suffices to exhibit one point off each of the two walls.
Only the old point and the two displacements are used. -/
theorem lowering_at {x : T} {s : ℝ≥0} (J : ℝ≥0 → Subgroup G)
    (anti : Antitone J) (mem : ∀ r g, g ∈ A.K x r ↔ ∃ t > r, g ∈ J t)
    (left : ∃ r < s, ∀ t, r < t → t ≤ s → J t = J s)
    (i : A.incident x) (hit : (A.pair x s i.val).survives (A.R (A.top i.val)).range)
    (positive : ∃ y, A.K y s = A.K x s ∧ A.U i.val ⊓ J s ≤ A.K y s)
    (negative : ∃ y, A.K y s = A.K x s ∧ A.Q i.val ⊓ J s ≤ A.K y s) :
    ∃ r < s, ∀ t, r < t → t < s → A.value x t ≠ ⊥ := by
  obtain ⟨y,hy,u⟩ := positive
  obtain ⟨z,hz,q⟩ := negative
  exact A.lowering i hit (strict_left J _ anti mem left) (hy ▸ u) (hz ▸ q)

end CutStep
end CuspidalInduction
