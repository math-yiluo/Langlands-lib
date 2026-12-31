import Langlands.Representation.CuspidalInduction.PurePart
/-! Passage to a compact subgroup, with the smaller restriction viewed in its
own ambient group. This also allows a continuous homomorphism of compact groups. -/
noncomputable section
namespace CuspidalInduction.Passage
universe uk
variable {κ : Type uk} [Field κ]
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Compact Langlands.Parahoric.Coefficients
universe u
section
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module κ A] [Module κ B]
def isoImage (f : A →ₗ[κ] B) (i : Function.Injective f) (W : Submodule κ B)
    (h : ∀ x, x ∈ W ↔ ∃ y, f y = x) : A ≃ₗ[κ] W :=
  LinearEquiv.ofBijective (f.codRestrict W fun y => (h _).mpr ⟨y,rfl⟩) (by
    constructor
    · intro x y e
      exact i (congrArg (fun v : W => v.val) e)
    intro x
    obtain ⟨y,hy⟩ := (h x.val).mp x.property
    exact ⟨y,Subtype.ext hy⟩)
theorem isoImage_val (f : A →ₗ[κ] B) (i : Function.Injective f) (W : Submodule κ B)
    (h : ∀ x, x ∈ W ↔ ∃ y, f y = x) (y : A) : (isoImage f i W h y).val = f y := rfl
end
variable {G J L H : Type u} [Group G] [Group J] [Group L] [Group H]
    [TopologicalSpace G] [TopologicalSpace J] [TopologicalSpace L] [TopologicalSpace H]
    [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup J] [CompactSpace J]
    [T2Space G] [TotallyDisconnectedSpace G] [T2Space J] [TotallyDisconnectedSpace J]
    {ι : L →* G} {ι₂ : H →* J} (D : Parahoric.Pair ι) (E : Parahoric.Pair ι₂)
    (hG : InvertibleProOrder κ G) (hJ : InvertibleProOrder κ J)
    (j : J →* G) (hj : Continuous j) (N : S κ G)

abbrev small := (pull j hj).obj N

theorem transported (P : Subgroup J) (x : N) :
    avg hJ (small j hj N) P x = avg hG N (P.map j) x :=
  avg_transport hJ hG (small j hj N) P N _ j rfl (LinearMap.id : Module.End κ N) (fun _ _ => rfl) x

theorem ordered (x : N) : (hom (project E hJ (small j hj N)) x).val =
    avg hG N (E.U.map j) (avg hG N (E.V.map j) x) :=
  (transported hG hJ j hj N E.U _).trans (congrArg (avg hG N (E.U.map j)) (transported hG hJ j hj N E.V x))

abbrev image := Small.SmallSpace hG N (E.U.map j) (E.V.map j)

theorem same (x : N) :
    x ∈ image E hG j N ↔ ∃ y : (res E hJ).obj (small j hj N), y.val = x := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,ordered E hG hJ j hj N v⟩
  rintro ⟨y,rfl⟩
  obtain ⟨v,rfl⟩ := project_surjective E hJ (small j hj N) y
  exact ⟨v,(ordered E hG hJ j hj N v).symm⟩

def realize : (res E hJ).obj (small j hj N) →ₗ[κ] N :=
  (hom (op E hJ (small j hj N))).range.toSubmodule.subtype

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem inj_realize : Function.Injective (realize E hJ j hj N) :=
  fun _ _ h => Subtype.ext h

def identify : (res E hJ).obj (small j hj N) ≃ₗ[κ] image E hG j N :=
  isoImage (realize E hJ j hj N) (inj_realize E hJ j hj N) (image E hG j N) (same E hG hJ j hj N)
theorem encoded (x : (res E hJ).obj (small j hj N)) : (identify E hG hJ j hj N x).val =
    realize E hJ j hj N x := isoImage_val _ _ _ _ x

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem realize_map (M : S κ G) (f : N ⟶ M) (x : (res E hJ).obj (small j hj N)) :
    realize E hJ j hj M (hom ((res E hJ).map ((pull j hj).map f)) x) = hom f (realize E hJ j hj N x) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem realize_act (h : H) (x : (res E hJ).obj (small j hj N)) :
    realize E hJ j hj N (((res E hJ).obj (small j hj N)).representation h x) =
      N.representation (j (ι₂ h)) (realize E hJ j hj N x) := rfl

variable
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

variable (hH : InvertibleProOrder κ H)
include hH in
theorem span_le (hE : E.IsProduct)
    (p : E.U.map j ≤ D.U) (q : E.V.map j ≤ D.V) :
    Components.purePart D hG N ≤ hull N.representation ⊤ (Components.purePart E hJ (small j hj N)) := by
  refine Components.minimal D hG N ((Small.range_le hG N p q).trans ?_) (hull.stable _ _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,v,hv,rfl⟩
  obtain ⟨x,rfl⟩ := (same E hG hJ j hj N v).mp hv
  obtain ⟨z,rfl⟩ := project_surjective E hJ (small j hj N) x
  exact hull.generate _ _ _ g (Subgroup.mem_top _) _
    (Components.ordered_le E hJ hH hE (small j hj N) ⟨z,rfl⟩)
end CuspidalInduction.Passage
