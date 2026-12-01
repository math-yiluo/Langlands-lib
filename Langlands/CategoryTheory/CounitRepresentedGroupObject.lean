import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommMon_

/-! # Group objects represented through a monoidal functor and a counit -/

noncomputable section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Limits Opposite CartesianMonoidalCategory MonObj
open scoped Obj

namespace Langlands.CategoryTheory.CounitRepresentedGroupObject

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₁} D] [CartesianMonoidalCategory D]
  (F : C ⥤ D) (G : D) [GrpObj G] (W : C) (ε : F.obj W ⟶ G)
  (h : ∀ T : C, Function.Bijective (fun p : T ⟶ W => F.map p ≫ ε))

/-- The presheaf of groups `T ↦ Hom(F T, G)` on `C`. -/
abbrev pointsFunctor : Cᵒᵖ ⥤ GrpCat.{v₁} :=
  F.op ⋙ yonedaGrpObj G

/-- If composing the image under `F` with `ε` is bijective on every test object, then `W`
represents the set-valued functor `T ↦ Hom(F T, G)`. -/
def representableBy : (pointsFunctor F G ⋙ forget GrpCat).RepresentableBy W where
  homEquiv {T} := Equiv.ofBijective (fun p : T ⟶ W => F.map p ≫ ε) (h T)
  homEquiv_comp f p := by
    change F.map (f ≫ p) ≫ ε = F.map f ≫ F.map p ≫ ε
    rw [F.map_comp, Category.assoc]

omit [CartesianMonoidalCategory C] in
theorem representableBy_homEquiv {T : C} (p : T ⟶ W) :
    (representableBy F G W ε h).homEquiv p = F.map p ≫ ε := rfl

/-- The group object structure on `W` transported from the group-valued functor it
represents. -/
abbrev grpObj : GrpObj W :=
  GrpObj.ofRepresentableBy W (pointsFunctor F G) (representableBy F G W ε h)

/-- The multiplication of the transported group structure. -/
theorem map_mul_comp :
    letI := grpObj F G W ε h
    F.map μ[W] ≫ ε = lift (F.map (fst W W) ≫ ε) (F.map (snd W W) ≫ ε) ≫ μ[G] :=
  (representableBy F G W ε h).homEquiv.apply_symm_apply _

/-- The unit of the transported group structure. -/
theorem map_one_comp :
    letI := grpObj F G W ε h
    F.map η[W] ≫ ε = toUnit (F.obj (𝟙_ C)) ≫ η[G] :=
  (representableBy F G W ε h).homEquiv.apply_symm_apply _

/-- The transported group structure is commutative when `G` is. -/
theorem isCommMonObj [BraidedCategory C] [BraidedCategory D] [IsCommMonObj G] :
    letI := grpObj F G W ε h
    IsCommMonObj W :=
  letI := grpObj F G W ε h
  ⟨by
    apply (representableBy F G W ε h).homEquiv.injective
    change F.map ((β_ W W).hom ≫ μ[W]) ≫ ε = F.map μ[W] ≫ ε
    rw [F.map_comp, Category.assoc, map_mul_comp, comp_lift_assoc, ← F.map_comp_assoc,
      ← F.map_comp_assoc, braiding_hom_fst, braiding_hom_snd, ← Hom.mul_def, ← Hom.mul_def,
      mul_comm]⟩

/-- The counit `ε` is a homomorphism from the image group object `F W` to `G`. -/
theorem isMonHom [F.Monoidal] :
    letI := grpObj F G W ε h
    IsMonHom ε :=
  letI := grpObj F G W ε h
  { one_hom := by
      rw [Functor.obj.η_def, Category.assoc, map_one_comp, ← Category.assoc,
        toUnit_unique (Functor.LaxMonoidal.ε F ≫ toUnit (F.obj (𝟙_ C))) (𝟙 _),
        Category.id_comp]
    mul_hom := by
      rw [Functor.obj.μ_def, Category.assoc, map_mul_comp, comp_lift_assoc,
        Functor.Monoidal.μ_fst_assoc, Functor.Monoidal.μ_snd_assoc]
      congr 1
      ext <;> simp }

end Langlands.CategoryTheory.CounitRepresentedGroupObject
