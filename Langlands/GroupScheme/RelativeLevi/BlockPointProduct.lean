import Langlands.GroupScheme.RelativeLevi.BlockPointModel
import Langlands.GroupScheme.Products

/-! # Block coordinates for a finite product of groups with scalar factors -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.BlockPointModel

open BlockCoordinates

variable {J : Type} {S : Scheme.{u}} {G H : GroupScheme S}
  {F K : J → GroupScheme S}

/-- The projections exhibit a product on points of every test scheme. -/
def IsPointProduct (π : ∀ a, G ⟶ F a) : Prop :=
  ∀ V : Over S, Function.Bijective (fun x : V ⟶ G.X => fun a => x ≫ (π a).hom.hom)

theorem isPointProduct_of_iso {I : Type u} [Finite I] (L : I → GroupScheme S)
    (e : J ≃ I) (f : G ≅ pi L) :
    IsPointProduct (F := fun a => L (e a)) (fun a => f.hom ≫ Limits.Pi.π L (e a)) := by
  intro V
  let E : (V ⟶ G.X) ≃ (∀ a, V ⟶ (L (e a)).X) :=
    (((Grp.forget _).mapIso f).homToEquiv.trans (piPointsEquiv L V).toEquiv).trans
      (Equiv.piCongrLeft' (fun i => V ⟶ (L i).X) e.symm)
  have he : (fun x : V ⟶ G.X => fun a => x ≫ (f.hom ≫ Limits.Pi.π L (e a)).hom.hom) = E := by
    funext x a
    exact (Category.assoc x f.hom.hom.hom (Limits.Pi.π L (e a)).hom.hom).symm
  rw [he]
  exact E.bijective

variable {π : ∀ a, G ⟶ F a} {ρ : ∀ a, H ⟶ K a}

theorem IsPointProduct.mem_range (hπ : IsPointProduct π) (hρ : IsPointProduct ρ)
    {f : H ⟶ G} {g : ∀ a, K a ⟶ F a} (h : ∀ a, f ≫ π a = ρ a ≫ g a)
    (V : Over S) (x : V ⟶ G.X) : x ∈ (SubgroupFunctor.range f).carrier V ↔
      ∀ a, x ≫ (π a).hom.hom ∈ (SubgroupFunctor.range (g a)).carrier V := by
  simp only [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y,rfl⟩ a
    refine ⟨y ≫ (ρ a).hom.hom, ?_⟩
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]
  · intro hx
    choose y hy using hx
    obtain ⟨z,rfl⟩ := (hρ V).surjective y
    refine ⟨z, (hπ V).injective ?_⟩
    funext a
    change (z ≫ f.hom.hom) ≫ (π a).hom.hom = x ≫ (π a).hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, h, Grp.comp_hom_hom, ← Category.assoc]
    exact hy a

private def atFactor {n : ℕ} {A : Type u} [CommRing A] (a : J) :
    Data J n A →* Data Unit n A where
  toFun x := (fun _ => x.1 a, fun _ => x.2 a)
  map_one' := rfl
  map_mul' _ _ := rfl

section Product

variable {n : ℕ} {R : CommRingCat.{u}}
  {G H U : GroupScheme (Spec R)} {F K M : J → GroupScheme (Spec R)}
  {π : ∀ a, G ⟶ F a} {ρ : ∀ a, H ⟶ K a} {σ : ∀ a, U ⟶ M a}
  {d : J → Unit → Fin n → ℕ} (hπ : IsPointProduct π) (C : ∀ a, BlockPointModel (d a) (F a))

private def productCoord (π : ∀ a, G ⟶ F a) (V : Over (Spec R)) :
    (V ⟶ G.X) →* Data J n Γ(V.left, ⊤) where
  toFun x := (fun a => ((C a).coord V (x ≫ (π a).hom.hom)).1 (),
    fun a => ((C a).coord V (x ≫ (π a).hom.hom)).2 ())
  map_one' := by simp only [MonObj.one_comp, map_one]; rfl
  map_mul' x y := by simp only [MonObj.mul_comp, map_mul]; rfl

/-- Assemble the coordinates and the multipliers of the factors simultaneously. -/
def product : BlockPointModel (fun a => d a ()) G where
  coord := productCoord C π
  restrict := by
    intro V V' f x
    apply Prod.ext <;> funext a <;>
      simp only [productCoord, MonoidHom.coe_mk, OneHom.coe_mk, Category.assoc,
        (C a).restrict f (x ≫ (π a).hom.hom)]
    rfl
  faithful V := by
    intro x y he
    apply (hπ V).injective
    funext a
    apply (C a).faithful V
    exact Prod.ext (funext fun ⟨⟩ => congrArg (fun z => z.1 a) he)
      (funext fun ⟨⟩ => congrArg (fun z => z.2 a) he)
  supported V x a := (C a).supported V (x ≫ (π a).hom.hom) ()
  lift V x hx hy := by
    have hl (a : J) := (C a).lift V (Units.map (atFactor (n := n) (A := Γ(V.left, ⊤)) a) x)
      (fun ⟨⟩ => hx a) (fun ⟨⟩ => hy a)
    choose y h using hl
    obtain ⟨z,rfl⟩ := (hπ V).surjective y
    exact ⟨z, Prod.ext (funext fun a => congrArg (fun v => v.1 ()) (h a))
      (funext fun a => congrArg (fun v => v.2 ()) (h a))⟩

variable {T : CommGroupScheme (Spec R)} {D : J → CommGroupScheme (Spec R)}
  {τ : ∀ a, T.toGrp ⟶ (D a).toGrp} {t : T.toGrp ⟶ G} {t' : ∀ a, (D a).toGrp ⟶ F a}
  {p : H ⟶ G} {p' : ∀ a, K a ⟶ F a} {r : U ⟶ H} {r' : ∀ a, M a ⟶ K a}

theorem product_diagonal (hτ : IsPointProduct (F := fun a => (D a).toGrp) τ)
    (ht : ∀ a, t ≫ π a = τ a ≫ t' a) (h : ∀ a, (C a).Diagonal (T := D a) (t' a)) :
    (product hπ C).Diagonal (T := T) t := by
  intro V x
  rw [hπ.mem_range hτ (g := t') ht]
  exact ⟨fun hx a => (h a V _).mp (hx a) (), fun hx a => (h a V _).mpr (fun ⟨⟩ => hx a)⟩

theorem product_triangular (hρ : IsPointProduct ρ)
    (hp : ∀ a, p ≫ π a = ρ a ≫ p' a) (h : ∀ a, (C a).Triangular (p' a)) :
    (product hπ C).Triangular p := by
  intro V x
  rw [hπ.mem_range hρ hp]
  exact ⟨fun hx a => (h a V _).mp (hx a) (), fun hx a => (h a V _).mpr (fun ⟨⟩ => hx a)⟩

theorem product_unitriangular (hρ : IsPointProduct ρ) (hσ : IsPointProduct σ)
    (hp : ∀ a, p ≫ π a = ρ a ≫ p' a) (hr : ∀ a, r ≫ ρ a = σ a ≫ r' a)
    (h : ∀ a, (C a).Unitriangular (p' a) (r' a)) :
    (product hπ C).Unitriangular p r := by
  intro V y
  rw [hρ.mem_range hσ hr]
  have he (a : J) : (y ≫ p.hom.hom) ≫ (π a).hom.hom = (y ≫ (ρ a).hom.hom) ≫ (p' a).hom.hom := by
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hp]
  unfold Unitriangular at h
  simp only [h, product, productCoord, MonoidHom.coe_mk, OneHom.coe_mk, he]
  exact ⟨fun hx => ⟨funext fun a => congrFun (hx a).1 (), fun a => (hx a).2 ()⟩,
    fun ⟨h₁,h₂⟩ a => ⟨funext fun ⟨⟩ => congrFun h₁ a, fun ⟨⟩ => h₂ a⟩⟩

end Product
end Langlands.GroupScheme.BlockPointModel
