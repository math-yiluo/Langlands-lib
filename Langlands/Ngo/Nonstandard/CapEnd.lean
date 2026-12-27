import Langlands.Ngo.Nonstandard.DerivedProjector
import Langlands.Ngo.Support.CharacterAverage

/-! # Endomorphisms preserving a derived cap action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

section General
variable {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] {H A : D} (c : H ⊗ A ⟶ A)

/-- The subring of endomorphisms intertwining the given action with itself. -/
def capEnd : Subring (End A) where
  carrier := {f | H ◁ f.asHom ≫ c = c ≫ f.asHom}
  zero_mem' := by
    change H ◁ (0 : A ⟶ A) ≫ c = c ≫ 0
    simp
  one_mem' := by
    change H ◁ 𝟙 A ≫ c = c ≫ 𝟙 A
    simp
  add_mem' {a b} ha hb := by
    change H ◁ a.asHom ≫ c = c ≫ a.asHom at ha
    change H ◁ b.asHom ≫ c = c ≫ b.asHom at hb
    change H ◁ (a.asHom + b.asHom) ≫ c = c ≫ (a.asHom + b.asHom)
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  neg_mem' {a} ha := by
    change H ◁ a.asHom ≫ c = c ≫ a.asHom at ha
    have neg : H ◁ (-a.asHom) = -(H ◁ a.asHom) := (tensorLeft H).map_neg
    change H ◁ (-a.asHom) ≫ c = c ≫ (-a.asHom)
    rw [neg, Preadditive.neg_comp, Preadditive.comp_neg, ha]
  mul_mem' {a b} ha hb := by
    change H ◁ a.asHom ≫ c = c ≫ a.asHom at ha
    change H ◁ b.asHom ≫ c = c ≫ b.asHom at hb
    change H ◁ (b.asHom ≫ a.asHom) ≫ c = c ≫ b.asHom ≫ a.asHom
    rw [whiskerLeft_comp, Category.assoc, ha, ← Category.assoc, hb, Category.assoc]

theorem mem_capEnd (f : End A) : f ∈ capEnd c ↔ H ◁ f.asHom ≫ c = c ≫ f.asHom := Iff.rfl

/-- Right multiplication by a scalar of the tensor unit respects every left action. -/
theorem rightScalar_mem_capEnd (a : 𝟙_ D ⟶ 𝟙_ D) :
    End.of ((ρ_ A).inv ≫ A ◁ a ≫ (ρ_ A).hom) ∈ capEnd c := by
  change H ◁ ((ρ_ A).inv ≫ A ◁ a ≫ (ρ_ A).hom) ≫ c = c ≫ (ρ_ A).inv ≫ A ◁ a ≫ (ρ_ A).hom
  rw [whiskerLeft_comp, whiskerLeft_comp,
    whiskerLeft_rightUnitor_inv, whiskerLeft_rightUnitor]
  simp only [Category.assoc, ← associator_naturality_right_assoc, Iso.hom_inv_id_assoc,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

end General

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left] {H A C : Db ℓ S.left} (c : H ⊗ A ⟶ A)
    {Γ : Type v} [CommGroup Γ] [Fintype Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ) (φ : Γ → End A)

local instance capPreadditive : MonoidalPreadditive (Db ℓ S.left) :=
  monoidalPreadditive_of_faithful (ProEtale.boundedConstructible (coeff ℓ S.left)).ι

/-- The character average and its polynomial correction preserve the action
as soon as the individual lifts do. No group law on the lifts is needed. -/
theorem corrected_capEnd (hφ : ∀ g, H ◁ (φ g).asHom ≫ c = c ≫ (φ g).asHom)
    (e : Retract C A) (m : ℕ)
    (he : End.of (e.r ≫ e.i) = 1 - (1 - characterAverage ℓ S κ φ ^ (m + 1)) ^ (m + 1)) :
    H ◁ (e.r ≫ e.i) ≫ c = c ≫ (e.r ≫ e.i) := by
  have avg : characterAverage ℓ S κ φ ∈ capEnd c := by
    refine (capEnd c).sum_mem fun g _ => (capEnd c).mul_mem ?_ ((mem_capEnd c (φ g)).2 (hφ g))
    exact rightScalar_mem_capEnd c _
  apply (mem_capEnd c (End.of (e.r ≫ e.i))).1
  rw [he]
  exact (capEnd c).sub_mem (capEnd c).one_mem ((capEnd c).pow_mem
    ((capEnd c).sub_mem (capEnd c).one_mem ((capEnd c).pow_mem avg _)) _)

end Langlands.Ngo.Nonstandard
