import Langlands.Ngo.Nonstandard.CapCycles
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-! # Derived cross products for the cap action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

universe u v w
open CategoryTheory CategoryTheory.MonoidalCategory Functor.LaxMonoidal
open DerivedCategory

namespace Langlands.Ngo.Nonstandard.CapDerived

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasDerivedCategory.{w} C] [Abelian.HasFunctorialFlatResolution C]
  (i j n : ℤ) (h : i + j = n)

local notation "H" => homologyFunctor C

/-- The cochain product, expressed with the cohomology functors on the derived category. -/
def representative (P K : CochainComplex C ℤ) :
    (H i).obj (Q.obj P) ⊗ (H j).obj (Q.obj K) ⟶ (H n).obj (Q.obj (P ⊗ K)) :=
  ((homologyFunctorFactors C i).hom.app P ⊗ₘ (homologyFunctorFactors C j).hom.app K) ≫
    CapCycles.product P K i j n h ≫ (homologyFunctorFactors C n).inv.app (P ⊗ K)

omit [Abelian.HasFunctorialFlatResolution C] in
@[reassoc]
theorem representative_map {P K P' K' : CochainComplex C ℤ} (f : P ⟶ P') (g : K ⟶ K') :
    ((H i).map (Q.map f) ⊗ₘ (H j).map (Q.map g)) ≫ representative i j n h P' K' =
      representative i j n h P K ≫ (H n).map (Q.map (f ⊗ₘ g)) := by
  have e : (homologyFunctorFactors C n).inv.app (P ⊗ K) ≫ (H n).map (Q.map (f ⊗ₘ g)) =
      HomologicalComplex.homologyMap (f ⊗ₘ g) n ≫ (homologyFunctorFactors C n).inv.app (P' ⊗ K') :=
    ((homologyFunctorFactors C n).inv.naturality (f ⊗ₘ g)).symm
  unfold representative
  rw [tensorHom_comp_tensorHom_assoc, homologyFunctorFactors_hom_naturality,
    homologyFunctorFactors_hom_naturality, ← tensorHom_comp_tensorHom, Category.assoc,
    CapCycles.product_naturality_assoc, Category.assoc, Category.assoc, e]

private theorem iso_μ (P K : CochainComplex C ℤ)
    (hp : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P) : IsIso (μ Q P K) := by
  let F := HomotopyCategory.quotient C (.up ℤ)
  have hp' : (HomotopyCategory.quasiIso C (.up ℤ)).kFlat (F.obj P) :=
    (HomotopyCategory.kFlat_quotient_obj_iff _).2 hp
  have h : IsIso (μ Qh (F.obj P) (F.obj K)) :=
    DerivedMonoidal.isIso_counit_app_app_of_kFlat_left Qh _ _ _ hp'
  let e := quotientCompQhIso C
  change IsIso ((e.inv.app P ⊗ₘ e.inv.app K) ≫
    (μ Qh (F.obj P) (F.obj K) ≫ Qh.map (μ F P K)) ≫ e.hom.app (P ⊗ K))
  infer_instance

private theorem models (A B : DerivedCategory C) :
    ∃ (P K : CochainComplex C ℤ) (_ : Q.obj P ≅ A) (_ : Q.obj K ≅ B), IsIso (μ Q P K) := by
  obtain ⟨P, p, hp, _, hP⟩ := CochainComplex.exists_quasiIso_flat_kFlat (Q.objPreimage A)
  have := (isIso_Q_map_iff_quasiIso C p).2 hp
  refine ⟨P, Q.objPreimage B, asIso (Q.map p) ≪≫ Q.objObjPreimageIso A,
    Q.objObjPreimageIso B, ?_⟩
  exact iso_μ _ _ hP

/-- Test the derived product by mapping to arbitrary models. The comparison from
the derived to the ordinary tensor need not be invertible on those models. -/
def Computes (A B : DerivedCategory C)
    (d : (H i).obj A ⊗ (H j).obj B ⟶ (H n).obj (A ⊗ B)) : Prop :=
  ∀ (P K : CochainComplex C ℤ) (f : A ⟶ Q.obj P) (g : B ⟶ Q.obj K),
    d ≫ (H n).map (f ⊗ₘ g) ≫ (H n).map (μ Q P K) =
      ((H i).map f ⊗ₘ (H j).map g) ≫ representative i j n h P K

private theorem roof {P K P' K' : CochainComplex C ℤ}
    (f : Q.obj P ⟶ Q.obj P') (g : Q.obj K ⟶ Q.obj K') [IsIso (μ Q P K)] :
    representative i j n h P K ≫ inv ((H n).map (μ Q P K)) ≫
      (H n).map (f ⊗ₘ g) ≫ (H n).map (μ Q P' K') =
    ((H i).map f ⊗ₘ (H j).map g) ≫ representative i j n h P' K' := by
  obtain ⟨R, r, hr, a, ha⟩ := right_fac f
  obtain ⟨S, s, hs, b, hb⟩ := right_fac g
  obtain ⟨L, l, hl, _, hL⟩ := CochainComplex.exists_quasiIso_flat_kFlat R
  have := (isIso_Q_map_iff_quasiIso C l).2 hl
  have hμ : IsIso (μ Q L S) := iso_μ _ _ hL
  have h₁ : Q.map (l ≫ r) ≫ f = Q.map (l ≫ a) := by
    rw [ha, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]
  have h₂ : Q.map s ≫ g = Q.map b := by rw [hb, IsIso.hom_inv_id_assoc]
  have h₃ : IsIso (Q.map (l ≫ r)) := by rw [Functor.map_comp]; infer_instance
  have h₄ : (H n).map (Q.map ((l ≫ r) ⊗ₘ s)) ≫ inv ((H n).map (μ Q P K)) =
      inv ((H n).map (μ Q L S)) ≫ (H n).map (Q.map (l ≫ r) ⊗ₘ Q.map s) := by
    apply (cancel_epi ((H n).map (μ Q L S))).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, ← Functor.map_comp, ← μ_natural,
      Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  apply (cancel_epi ((H i).map (Q.map (l ≫ r)) ⊗ₘ (H j).map (Q.map s))).mp
  rw [representative_map_assoc, reassoc_of% h₄, ← Functor.map_comp_assoc,
    tensorHom_comp_tensorHom, h₁, h₂, ← Functor.map_comp, μ_natural,
    Functor.map_comp, IsIso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc,
    ← Functor.map_comp, ← Functor.map_comp, h₁, h₂, representative_map]

theorem ext {A B : DerivedCategory C} {D : C} {a b : D ⟶ (H n).obj (A ⊗ B)}
    (e : ∀ (P K : CochainComplex C ℤ) (f : A ⟶ Q.obj P) (g : B ⟶ Q.obj K),
      a ≫ (H n).map (f ⊗ₘ g) ≫ (H n).map (μ Q P K) =
        b ≫ (H n).map (f ⊗ₘ g) ≫ (H n).map (μ Q P K)) : a = b := by
  obtain ⟨P, K, p, k, hμ⟩ := models A B
  exact (cancel_mono ((H n).map (p.inv ⊗ₘ k.inv) ≫ (H n).map (μ Q P K))).mp
    (e P K p.inv k.inv)

/-- A single product works for every choice of target models and maps to them. -/
theorem exists_unique (A B : DerivedCategory C) : ∃! d, Computes i j n h A B d := by
  obtain ⟨P, K, p, k, hμ⟩ := models A B
  let d := ((H i).map p.inv ⊗ₘ (H j).map k.inv) ≫ representative i j n h P K ≫
    inv ((H n).map (μ Q P K)) ≫ (H n).map (p.hom ⊗ₘ k.hom)
  have hd : Computes i j n h A B d := by
    intro P' K' f g
    dsimp only [d]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, tensorHom_comp_tensorHom, roof,
      tensorHom_comp_tensorHom_assoc, ← Functor.map_comp, ← Functor.map_comp,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  refine ⟨d, hd, fun b hb => ext n ?_⟩
  intro P' K' f g
  exact (hb _ _ f g).trans (hd _ _ f g).symm

/-- The ordinary cohomology cross product with values in the derived tensor. -/
def product (A B : DerivedCategory C) :
    (H i).obj A ⊗ (H j).obj B ⟶ (H n).obj (A ⊗ B) :=
  (exists_unique i j n h A B).exists.choose

theorem computes (A B : DerivedCategory C) :
    Computes i j n h A B (product i j n h A B) :=
  (exists_unique i j n h A B).exists.choose_spec

@[reassoc]
theorem product_map {A B A' B' : DerivedCategory C} (a : A ⟶ A') (b : B ⟶ B') :
    ((H i).map a ⊗ₘ (H j).map b) ≫ product i j n h A' B' =
      product i j n h A B ≫ (H n).map (a ⊗ₘ b) := by
  apply ext n
  intro P K f g
  rw [Category.assoc, computes i j n h A' B' P K f g,
    tensorHom_comp_tensorHom_assoc, ← Functor.map_comp, ← Functor.map_comp,
    Category.assoc, ← Functor.map_comp_assoc, tensorHom_comp_tensorHom,
    computes i j n h A B P K (a ≫ f) (b ≫ g)]

end Langlands.Ngo.Nonstandard.CapDerived
