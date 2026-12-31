import Langlands.Representation.CuspidalInduction.ConsistentStep
import Langlands.Representation.CuspidalInduction.AtPoint
/-! Incidence. Once the old propagation has been placed in this apartment,
one fixed constituent of the Levi restriction suffices throughout the flat.
A cell with zero stalk is allowed in the covering argument. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep Filter Topology
open scoped NNReal
universe u v a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b s : ℝ≥0} (A : CutStep π T X I b)
    {L H U Q : Subgroup G} [CompactSpace L] [CompactSpace H]
    {P : Set T}
    (D : ∀ x ∈ P, AtPoint (A.K x s) L U Q)
    (E : ∀ x ∈ P, AtPoint (A.K x b) H U Q)
    (N : S κ L) (N' : S κ H)

local instance covered (x : T) (s : ℝ≥0) : CompactSpace (A.K x s) :=
  isCompact_iff_compactSpace.mp (A.compact x s)

def through (P : Set T) (z : T) (R : Module.End κ V) : Prop :=
  ∃ C : Set T, C ⊆ P ∧ z ∈ closure C ∧ ∀ t ∈ C, A.old t = R

theorem across_flat (hs : s < b) (h : H ≤ L)
    (sn : N.IsIrreducible) (sn' : N'.IsIrreducible)
    (f : N' ⟶ Blocks.down h N) (inj : Function.Injective (hom f))
    (old : ∀ w (hw : w ∈ P), (E w hw).part (A.units w b) A.smooth N' ≤ (A.old w).range)
    (z : T) (hz : z ∈ P) (R : Module.End κ V) (cell : A.through P z R) :
    (D z hz).part (A.units z s) A.smooth N ≤ R.range := by
  obtain ⟨C,hC,inc,constant⟩ := cell
  have central := central_at_incident A.equiv (fun t => A.K t b) A.central inc
    constant (A.across z s b hs)
  obtain ⟨w,hw,sub⟩ := ((mem_closure_iff_frequently.mp inc).and_eventually
    (A.across z s b hs)).exists
  apply (D z hz).transfer (A.units z s) (A.units w b) (E w (hC hw)) A.smooth N N' sub.1 h sn sn' f inj _ central.full
  rw [← constant w hw]
  exact old w (hC hw)

/-- The full-dimensional cells meeting z in this flat include a cell
with zero old stalk, or supply an incident summand using these radicals. -/
def covers (P : Set T) (U Q : Subgroup G) : Prop :=
  ∀ z ∈ P, A.through P z 0 ∨ ∃ j : A.incident z,
    A.U j.val = U ∧ A.Q j.val = Q ∧ A.region (A.top j.val) ⊆ P

theorem into_value (hs : s < b) (sn : N.IsIrreducible)
    (cover : A.covers P U Q) (z : T) (hz : z ∈ P)
    (all : ∀ R, A.through P z R → (D z hz).part (A.units z s) A.smooth N ≤ R.range) :
    (D z hz).part (A.units z s) A.smooth N ≤ A.value z s := by
  rcases cover z hz with zero|⟨j,u,q,inside⟩
  · exact (all _ zero).trans (by rw [LinearMap.range_zero];exact bot_le)
  have le := all (A.R (A.top j.val)) ⟨_,inside,j.property,A.constant _⟩
  have pure := (D z hz).pure (A.units z s) A.smooth N sn (A.pair z s j.val) rfl
    (congrArg (fun J => J ⊓ A.K z s) u) (congrArg (fun J => J ⊓ A.K z s) q)
  refine le_trans ?_ ((A.layer z hs).incl j)
  rw [(A.layer z hs).term_eq]
  exact le_inf le pure

theorem incidence (hs : s < b) (h : H ≤ L) (sn : N.IsIrreducible)
    {x : T} (hx : x ∈ P) (i : A.incident x) (inside : A.region (A.top i.val) ⊆ P)
    (M : Subrepresentation (π.comp (A.K x s).subtype)) (simple : IsAtom M)
    (start : M.toSubmodule ≤ (D x hx).part (A.units x s) A.smooth N)
    (from_old : M.toSubmodule ≤ (A.R (A.top i.val)).range)
    (choice : ∀ Y : S κ H, Y.IsIrreducible → ∀ y (hy : y ∈ A.region (A.top i.val)),
      (∃ a ∈ (E y (inside hy)).part (A.units y b) A.smooth Y, a ∈ (A.old y).range ∧ a ≠ 0) →
      ∀ w (hw : w ∈ P), (E w hw).part (A.units w b) A.smooth Y ≤ (A.old w).range)
    (cover : A.covers P U Q) :
    ∀ z (hz : z ∈ P), (D z hz).part (A.units z s) A.smooth N ≤ A.value z s := by
  obtain ⟨Y,sy,f,inj⟩ := Blocks.constituent ((E x hx).levi_units (A.units x b)) h N sn
  have inc : x ∈ closure (A.region (A.top i.val)) := i.property
  obtain ⟨y,hy,sub⟩ := ((mem_closure_iff_frequently.mp inc).and_eventually
    (A.across x s b hs)).exists
  obtain ⟨a,ha,hay,ne⟩ := (D x hx).touch (A.units x s) (A.units y b) (E y (inside hy)) A.smooth N Y
    sub.1 h sn sy f inj M simple start
  have old := choice Y sy y hy ⟨a,hay,by rw [A.constant _ y hy];exact from_old ha,ne⟩
  exact fun z hz => A.into_value D N hs sn cover z hz
    (A.across_flat D E N Y hs h sn sy f inj old z hz)

end CuspidalInduction.CutStep
