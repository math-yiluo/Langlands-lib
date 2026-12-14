import Langlands.GroupScheme.RelativeLevi.InducedCenterProduct

/-! # Lifting homomorphisms to products detected on test schemes -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
universe u

namespace Langlands.GroupScheme.BlockPointModel.IsPointProduct

variable {S : Scheme.{u}} {J : Type} {G H : GroupScheme S}
  {F : J → GroupScheme S} {π : ∀ j, G ⟶ F j}

/-- The homomorphism to a product with given components. -/
def lift (h : IsPointProduct π) (f : ∀ j, H ⟶ F j) : H ⟶ G :=
  (h.exists_lift f).choose

@[simp] theorem lift_π (h : IsPointProduct π) (f : ∀ j, H ⟶ F j) (j : J) :
    h.lift f ≫ π j = f j := (h.exists_lift f).choose_spec j

theorem hom_ext (h : IsPointProduct π) {f g : H ⟶ G}
    (he : ∀ j, f ≫ π j = g ≫ π j) : f = g := by
  apply hom_ext_points
  intro V x
  apply (h V).1
  funext j
  change (x ≫ f.hom.hom) ≫ (π j).hom.hom = (x ≫ g.hom.hom) ≫ (π j).hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, he j]

/-- The product universal property for group-scheme morphisms. -/
def homEquiv (h : IsPointProduct π) (H : GroupScheme S) : (H ⟶ G) ≃ (∀ j, H ⟶ F j) where
  toFun f j := f ≫ π j
  invFun := h.lift
  left_inv f := h.hom_ext (h.lift_π (fun j => f ≫ π j))
  right_inv f := funext (h.lift_π f)

/-- The lift of the component centre maps composed with the corresponding
projections represents the product centre. -/
theorem center_lift (h : IsPointProduct π) {K : J → GroupScheme S}
    {ρ : ∀ j, H ⟶ K j} (hρ : IsPointProduct ρ) (z : ∀ j, K j ⟶ F j)
    (hz : ∀ j, (center (F j)).IsRepresentedBy (z j)) :
    (center G).IsRepresentedBy (h.lift (fun j => ρ j ≫ z j)) :=
  h.center_represented hρ (g := z) (h.lift_π _) hz

end Langlands.GroupScheme.BlockPointModel.IsPointProduct
