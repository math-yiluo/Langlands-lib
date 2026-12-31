import Langlands.Representation.CuspidalInduction.OrderedSpan
import Langlands.Representation.CuspidalInduction.Opposite
import Langlands.Representation.CuspidalInduction.Selector

/-! The pure component equals both the image of the left counit and the
span of the translates of the ordered product. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Compact Langlands.Parahoric.Coefficients
universe u v

section Span
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]

def Stable (π : Representation κ G V) (H : Subgroup G) (W : Submodule κ V) : Prop :=
  ∀ g ∈ H, ∀ v ∈ W, π g v ∈ W

def hull (π : Representation κ G V) (K : Subgroup G) (W : Submodule κ V) :
    Submodule κ V := Submodule.span κ {v | ∃ g ∈ K, ∃ w ∈ W, π g w = v}

namespace hull
variable (π : Representation κ G V) (K : Subgroup G) (W : Submodule κ V)

theorem generate (g : G) (hg : g ∈ K) (w : V) (hw : w ∈ W) : π g w ∈ hull π K W :=
  Submodule.subset_span ⟨g,hg,w,hw,rfl⟩

theorem contains : W ≤ hull π K W := by
  intro v hv
  simpa using generate π K W 1 (K.one_mem) v hv

theorem minimal {Z : Submodule κ V} (h : W ≤ Z) (hs : Stable π K Z) : hull π K W ≤ Z := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,w,hw,rfl⟩
  exact hs g hg w (h hw)

theorem stable : Stable π K (hull π K W) := by
  intro g hg
  suffices le : hull π K W ≤ (hull π K W).comap (π g) from fun _ hv => le hv
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,v,hv,rfl⟩
  have h := generate π K W (g*u) (K.mul_mem hg hu) _ hv
  rw [map_mul,Module.End.mul_apply] at h
  exact h

end hull
end Span

namespace Components
variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    {ι : L →* G} (D : Parahoric.Pair ι) (hG : InvertibleProOrder κ G) (hL : InvertibleProOrder κ L) (p : D.IsProduct) (N : S κ G)

def active (T : S κ G) : Prop := Nontrivial ((res D hG).obj T)

def purePart := part (active D hG) N

def projector (p : D.IsProduct) : Selector (active D hG) where
  act X := E D hG hL X p
  compatible f x := natural D hG hL p _ f x
  yes X hX h := on_simple D hG hL p X hX h
  no X _ h := kills D hG hL p X (not_nontrivial_iff_subsingleton.mp h)

theorem part_eq : purePart D hG N = (hom (counit D hG hL N p)).toLinearMap.range :=
  ((projector D hG hL p).range hG N).symm.trans (range_eq D hG hL p N)

include p hL in
theorem ordered_le : Small.SmallSpace hG N D.U D.V ≤ purePart D hG N := by
  rw [purePart,← (projector D hG hL p).range hG]
  rintro _ ⟨x,rfl⟩
  exact ⟨_,fix_ordered D hG hL p N x⟩

/- Minimality is useful even when the original module is not finite-dimensional. -/
theorem minimal {W : Submodule κ N} (h : Small.SmallSpace hG N D.U D.V ≤ W)
    (s : Stable N.representation ⊤ W) : purePart D hG N ≤ W := by
  apply least
  intro T hi act i x
  let _ : Nontrivial ((res D hG).obj T) := act
  obtain ⟨v,hv⟩ := exists_ne (0 : (res D hG).obj T)
  have nv : v.val ≠ 0 := fun e => hv (Subtype.ext e)
  have all : (⊤ : Submodule κ T) ≤ W.comap (hom i).toLinearMap := by
    rw [← span_range_orbit_eq_top hi nv]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change hom i (T.representation g v.val) ∈ W
    erw [(hom i).isIntertwining _ _ g v.val]
    exact s g (Subgroup.mem_top _) _ (h (hom ((res D hG).map i) v).property)
  exact all Submodule.mem_top

include p hL in
theorem formula :
    purePart D hG N = hull N.representation ⊤ (Small.SmallSpace hG N D.U D.V) := by
  apply le_antisymm
  · exact minimal D hG N (hull.contains ..) (hull.stable _ _ _)
  exact hull.minimal _ _ _ (ordered_le D hG hL p N) (fun g _ _ h => stable g h)

theorem canonical_left_inverse (v : (ind D hG).obj ((res D hG).obj N)) :
    hom (unit D hG hL N) (hom (counit D hG hL N p) v) = v ∧
    ∀ w ∈ part (fun T => ¬active D hG T) N, hom (unit D hG hL N) w = 0 := by
  refine ⟨inverse D hG hL p N v,?_⟩
  intro w hw
  have h : E D hG hL N p w = 0 := (projector D hG hL p).kills hw
  rw [← complementary D hG hL p N w,h,map_zero]

end Components
end CuspidalInduction
