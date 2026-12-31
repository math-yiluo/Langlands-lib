import Langlands.Representation.CuspidalInduction.CoverSection

/-! The image of a splitting on the union. For a subgroup whose
elements occur pairwise in a common domain, intersection with the image
gives a genuine subgroup. This applies to entire unipotent radicals. -/
noncomputable section
namespace CuspidalInduction.Cover.SectionAt
open Langlands
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G} {K : T → Subgroup G} (j : SectionAt q K)

def image : Set E := {e | ∃ x, e ∈ (j.lift x).range}

theorem image_lift {x : T} (a : K x) : j.lift x a ∈ j.image :=
  ⟨x,a,rfl⟩

theorem unique {e : E} (he : e ∈ j.image) {x : T} (a : K x) (eq : a.val = q e) :
    e = j.lift x a := by
  obtain ⟨y,b,rfl⟩ := he
  exact (j.overlap b a (eq.trans (j.proj y b))).symm

theorem injective : Set.InjOn q j.image := by
  rintro e he _ ⟨x,a,rfl⟩ eq
  exact j.unique he a ((j.proj x a).symm.trans eq.symm)

theorem conjugate (e a : E) (ha : a ∈ j.image)
    (stable : ∀ x, ∃ y, MovesGroup (q e) (K x) (K y)) :
    e * a * e⁻¹ ∈ j.image := by
  obtain ⟨x,b,rfl⟩ := ha
  obtain ⟨y,hy⟩ := stable x
  exact ⟨y,⟨_,(hy b.val).mp b.property⟩,j.equiv e x y b _ rfl⟩

def Paired (K : T → Subgroup G) (U : Subgroup G) :=
  ∀ a ∈ U, ∀ b ∈ U, ∃ x, a ∈ K x ∧ b ∈ K x

variable {U W : Subgroup G}

def above (h : Paired K U) : Subgroup E where
  carrier := {e | q e ∈ U ∧ e ∈ j.image}
  one_mem' := by
    obtain ⟨x,_,_⟩ := h 1 U.one_mem 1 U.one_mem
    exact ⟨by rw [map_one];exact U.one_mem,x,1,map_one _⟩
  mul_mem' := by
    intro a b ha hb
    obtain ⟨x,hx,hy⟩ := h _ ha.1 _ hb.1
    refine ⟨by rw [map_mul];exact U.mul_mem ha.1 hb.1,x,⟨_,(K x).mul_mem hx hy⟩,?_⟩
    exact (map_mul (j.lift x) ⟨_,hx⟩ ⟨_,hy⟩).trans
      (congrArg₂ (· * ·) (j.unique ha.2 ⟨_,hx⟩ rfl).symm (j.unique hb.2 ⟨_,hy⟩ rfl).symm)
  inv_mem' := by
    rintro _ ⟨hU,x,a,rfl⟩
    exact ⟨by rw [map_inv];exact U.inv_mem hU,x,a⁻¹,map_inv _ _⟩

theorem projects (h : Paired K U) : (j.above h).map q = U := by
  ext g
  constructor
  · rintro ⟨e,he,rfl⟩
    exact he.1
  intro hg
  obtain ⟨x,hx,_⟩ := h g hg g hg
  let a : K x := ⟨g,hx⟩
  exact ⟨j.lift x a,⟨by rw [j.proj]; exact hg,j.image_lift a⟩,j.proj x a⟩

theorem above_mono (h : Paired K U) (k : Paired K W) (le : U ≤ W) :
    j.above h ≤ j.above k := fun _ he => ⟨le he.1,he.2⟩

theorem moves (h : Paired K U) (k : Paired K W)
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    {e : E} (m : MovesGroup (q e) U W) :
    MovesGroup e (j.above h) (j.above k) := by
  intro a
  constructor
  · rintro ⟨ha,hi⟩
    exact ⟨by rw [map_mul,map_mul,map_inv];exact (m _).mp ha,
      j.conjugate e a hi (stable _)⟩
  rintro ⟨ha,hi⟩
  rw [map_mul,map_mul,map_inv] at ha
  refine ⟨(m _).mpr ha,?_⟩
  simpa [mul_assoc] using j.conjugate e⁻¹ _ hi (stable _)

end CuspidalInduction.Cover.SectionAt
