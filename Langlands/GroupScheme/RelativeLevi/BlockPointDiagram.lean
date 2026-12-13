import Langlands.GroupScheme.RelativeLevi.BlockPointProduct
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Products of block diagrams with diagonal projection -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.BlockPointModel

section Projections

variable {J : Type} {S : Scheme.{u}} {G H : GroupScheme S}
  {F K : J → GroupScheme S} {π : ∀ a, G ⟶ F a} {ρ : ∀ a, H ⟶ K a}

theorem IsPointProduct.postIso (hπ : IsPointProduct π) (e : ∀ a, F a ≅ K a) :
    IsPointProduct (fun a => π a ≫ (e a).hom) := by
  intro V
  let E := Equiv.piCongrRight (fun a => (((Grp.forget _).mapIso (e a)).homToEquiv : (V ⟶ (F a).X) ≃ (V ⟶ (K a).X)))
  have he : (fun x : V ⟶ G.X => fun a => x ≫ (π a ≫ (e a).hom).hom.hom) =
      E ∘ (fun x => fun a => x ≫ (π a).hom.hom) := by
    funext x a
    exact (Category.assoc x (π a).hom.hom (e a).hom.hom.hom).symm
  rw [he]
  exact E.bijective.comp (hπ V)

theorem isPointProduct_single (e : G ≅ H) :
    IsPointProduct (F := fun _ : Unit => H) (fun _ => e.hom) := by
  intro V
  let E : (V ⟶ G.X) ≃ (V ⟶ H.X) := ((Grp.forget _).mapIso e).homToEquiv
  exact ⟨fun _ _ h => E.injective (congrFun h ()), fun x =>
    ⟨E.symm (x ()), funext fun ⟨⟩ => E.apply_symm_apply _⟩⟩

/-- A point is killed precisely when its image in every target factor is trivial. -/
theorem IsPointProduct.mem_kernel (hπ : IsPointProduct π) {f : H ⟶ G}
    {g : ∀ a, K a ⟶ F a} (h : ∀ a, f ≫ π a = ρ a ≫ g a)
    (V : Over S) (y : V ⟶ H.X) : y ∈ (SubgroupFunctor.range (kernelι f)).carrier V ↔
      ∀ a, y ≫ (ρ a).hom.hom ∈ (SubgroupFunctor.range (kernelι (g a))).carrier V := by
  simp only [mem_range_kernelι_iff]
  rw [← (hπ V).injective.eq_iff, funext_iff]
  simp only [MonObj.one_comp, Category.assoc, ← Grp.comp_hom_hom, h]

end Projections

variable {R : CommRingCat.{u}} {G H : GroupScheme (Spec R)} {T : CommGroupScheme (Spec R)}
  {t : T.toGrp ⟶ G} {p : H ⟶ G} {δ : H ⟶ T.toGrp}

/-- Matrix coordinates with a diagonal subgroup, triangular subgroup and a projection
whose kernel is detected by unit diagonal entries and multipliers. -/
structure Diagram (J : Type) (n : ℕ) {G H : GroupScheme (Spec R)} {T : CommGroupScheme (Spec R)}
    (t : T.toGrp ⟶ G) (p : H ⟶ G) (δ : H ⟶ T.toGrp) where
  label : J → Fin n → ℕ
  model : BlockPointModel label G
  diagonal : model.Diagonal (T := T) t
  triangular : model.Triangular p
  unipotent : model.Unitriangular p (kernelι δ)

namespace Diagram

variable {J : Type} {n : ℕ} {F K : J → GroupScheme (Spec R)} {D : J → CommGroupScheme (Spec R)}
  {π : ∀ a, G ⟶ F a} {ρ : ∀ a, H ⟶ K a} {τ : ∀ a, T.toGrp ⟶ (D a).toGrp}
  {t' : ∀ a, (D a).toGrp ⟶ F a} {p' : ∀ a, K a ⟶ F a} {δ' : ∀ a, K a ⟶ (D a).toGrp}

/-- Assemble the three subgroup tests through compatible projections. -/
def product (hπ : IsPointProduct π) (hρ : IsPointProduct ρ)
    (hτ : IsPointProduct (F := fun a => (D a).toGrp) τ)
    (ht : ∀ a, t ≫ π a = τ a ≫ t' a) (hp : ∀ a, p ≫ π a = ρ a ≫ p' a)
    (hδ : ∀ a, δ ≫ τ a = ρ a ≫ δ' a)
    (L : ∀ a, Diagram Unit n (T := D a) (t' a) (p' a) (δ' a)) : Diagram J n (T := T) t p δ where
  label a := (L a).label ()
  model := BlockPointModel.product hπ (fun a => (L a).model)
  diagonal := product_diagonal (T := T) (D := D) hπ (fun a => (L a).model) hτ ht
    (fun a => (L a).diagonal)
  triangular := product_triangular hπ (fun a => (L a).model) hρ hp (fun a => (L a).triangular)
  unipotent := by
    intro V y
    rw [hτ.mem_kernel (g := δ') hδ]
    have he (a : J) : (y ≫ p.hom.hom) ≫ (π a).hom.hom =
        (y ≫ (ρ a).hom.hom) ≫ (p' a).hom.hom := by
      rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hp]
    change (∀ a, _) ↔ (fun a => ((L a).model.coord V ((y ≫ p.hom.hom) ≫ (π a).hom.hom)).2 ()) = 1 ∧
      ∀ a i, ((L a).model.coord V ((y ≫ p.hom.hom) ≫ (π a).hom.hom)).1 () i i = 1
    simp only [he, fun a => (L a).unipotent V (y ≫ (ρ a).hom.hom)]
    exact ⟨fun hx => ⟨funext fun a => congrFun (hx a).1 (), fun a => (hx a).2 ()⟩,
      fun ⟨h₁,h₂⟩ a => ⟨funext fun ⟨⟩ => congrFun h₁ a, fun ⟨⟩ => h₂ a⟩⟩

/-- Transport a single-multiplier diagram along isomorphisms of its three groups. -/
def ofIso {F K : GroupScheme (Spec R)} {D : CommGroupScheme (Spec R)}
    {t' : D.toGrp ⟶ F} {p' : K ⟶ F} {δ' : K ⟶ D.toGrp}
    (e : G ≅ F) (i : H ≅ K) (j : T.toGrp ≅ D.toGrp)
    (ht : t ≫ e.hom = j.hom ≫ t') (hp : p ≫ e.hom = i.hom ≫ p')
    (hδ : δ ≫ j.hom = i.hom ≫ δ') (L : Diagram Unit n (T := D) t' p' δ') :
    Diagram Unit n (T := T) t p δ :=
  product (T := T) (D := fun _ => D) (t' := fun _ => t') (p' := fun _ => p') (δ' := fun _ => δ')
    (isPointProduct_single e) (isPointProduct_single i) (isPointProduct_single j)
    (fun _ => ht) (fun _ => hp) (fun _ => hδ) (fun _ => L)

end Diagram
end Langlands.GroupScheme.BlockPointModel
