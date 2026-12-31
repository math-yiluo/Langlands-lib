import Langlands.Representation.CuspidalInduction.KernelImageOrder
import Langlands.Representation.CuspidalInduction.CoverCore
import Langlands.Representation.Compact.ProPOrder

/-! Orders in A.4, including finite abstract quotients of the entire preimage. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands.Cohomology Langlands.Compact
variable {G E : Type*} [Group G] [Group E]

def overSubgroup (q : E →* G) (H : Subgroup G) : H.comap q →* H :=
  (q.comp (H.comap q).subtype).codRestrict H (fun a => a.property)

def overKernel (q : E →* G) (H : Subgroup G) :
    (overSubgroup q H).ker ≃* q.ker where
  toFun a := ⟨a.val.val,congrArg Subtype.val (MonoidHom.mem_ker.mp a.property)⟩
  invFun z := ⟨⟨z.val,show q z.val ∈ H from by
    rw [MonoidHom.mem_ker.mp z.property]
    exact H.one_mem⟩,MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp z.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace E] {q : E →* G} {H : Subgroup G} {p : ℕ}
    {κ : Type*} [Field κ] {χ : q.ker →* κˣ}
    {A : Type*} [Group A] [Finite A]

theorem finite_preimage_order (ext : Extension q) (pro : IsProPSubgroup p H)
    (f : H.comap q →* A) (sur : Function.Surjective f) :
    ∃ a : ℕ, Nat.card A = Nat.card ((overSubgroup q H).ker.map f) * p ^ a ∧
      Nat.card A ∣ Nat.card q.ker * p ^ a := by
  have onto : Function.Surjective (overSubgroup q H) := by
    rintro ⟨x,hx⟩
    obtain ⟨e,rfl⟩ := ext.onto x
    exact ⟨⟨e,hx⟩,rfl⟩
  have bound := kernel_image_order pro _ onto f sur
  rw [Nat.card_congr (overKernel q H).toEquiv] at bound
  exact bound

theorem finite_preimage_units (ext : Extension q) (pro : IsProPSubgroup p H)
    (hp : (p : κ) ≠ 0) (inj : Function.Injective χ)
    (f : H.comap q →* A) (sur : Function.Surjective f) :
    (∃ a : ℕ, Nat.card A ∣ Nat.card q.ker * p ^ a) ∧ IsUnit (Nat.card A : κ) := by
  obtain ⟨a,_,hd⟩ := finite_preimage_order ext pro f sur
  let _ : Finite q.ker := ext.finite
  refine ⟨⟨a,hd⟩, InvertibleProOrder.isUnit_of_dvd hd ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (kernel_units inj).mul ((isUnit_iff_ne_zero.mpr hp).pow a)

theorem preimage_proOrder (ext : Extension q) (pro : IsProPSubgroup p H)
    (hp : (p : κ) ≠ 0) (inj : Function.Injective χ) :
    InvertibleProOrder κ (H.comap q) := by
  intro A _ _ _ _ f _ sur
  exact (finite_preimage_units ext pro hp inj f sur).2

/-- A section group has invertible pro-order already by the downstairs bound. -/
theorem section_proOrder (pro : IsProPSubgroup p H) (hp : (p : κ) ≠ 0)
    (s : H →* E) (hs : Continuous s) : InvertibleProOrder κ s.range := by
  let _ := pro.compactSpace
  exact (InvertibleProOrder.of_isProPSubgroup pro (isUnit_iff_ne_zero.mpr hp)).of_surjective
    s.rangeRestrict (hs.subtype_mk _) s.rangeRestrict_surjective

end CuspidalInduction.Cover
