import Langlands.GroupScheme.Loop.CosetComparison

/-! # Changing integral models on the punctured disc -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

variable {K : Type u} [Field K]
  {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}

/-- The structural map of the puncture factors through the generic point. -/
def toGeneric (A : CommAlgCat.{u} K) :
    puncturedSpec (k := CommRingCat.of K) A ⟶
      Over.mk (Spec.algebraMap (PowerSeries K) (LaurentSeries K)) := by
  let i : CommAlgCat.of K K ⟶ A := CommAlgCat.ofHom (Algebra.ofId K A)
  refine Over.homMk (Spec.map (CommRingCat.ofHom (laurentMap (k := CommRingCat.of K) i))) ?_
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  erw [← Spec.map_comp]
  congr 1
  ext x
  exact laurentMap_coe (k := CommRingCat.of K) i x

private theorem sections_comp {S : Scheme.{u}} {G G' : GroupScheme S} (f : G ⟶ G')
    {D Z : Over S} (j : Z ⟶ D) (x : Over.mk j.left ⟶ ((baseChange D.hom).obj G).X) :
    sectionsEquiv G' j (x ≫ ((baseChange D.hom).map f).hom.hom) =
      sectionsEquiv G j x ≫ f.hom.hom := by
  have h := baseChangePointsEquiv_comp D.hom f (Over.mk j.left) x
  apply Over.OverMorphism.ext
  rw [Over.comp_left, sectionsEquiv_left, sectionsEquiv_left]
  have hh := congrArg (fun y => y.left) h
  rw [Over.comp_left, baseChangePointsEquiv_left, baseChangePointsEquiv_left] at hh
  exact hh

/-- A generic isomorphism induces a bijection on loops over every coefficient algebra. -/
theorem bijective_loops (f : J ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
    (A : CommAlgCat.{u} K) :
    Function.Bijective (fun g : puncturedSpec (k := CommRingCat.of K) A ⟶ J.X => g ≫ f.hom.hom) := by
  let b := Spec.algebraMap (PowerSeries K) (LaurentSeries K)
  let e := asIso ((baseChange b).map f)
  let j := toGeneric A
  let g : (puncturedSpec (k := CommRingCat.of K) A ⟶ H.X) →
      (puncturedSpec (k := CommRingCat.of K) A ⟶ J.X) := fun x =>
    sectionsEquiv J j ((sectionsEquiv H j).symm x ≫ e.inv.hom.hom)
  have h1 : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congrArg (fun a => a.hom.hom) e.hom_inv_id
  have h2 : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congrArg (fun a => a.hom.hom) e.inv_hom_id
  refine Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := (sectionsEquiv J j).surjective x
    change sectionsEquiv J j ((sectionsEquiv H j).symm (_ ≫ f.hom.hom) ≫ e.inv.hom.hom) = _
    rw [← sections_comp, MulEquiv.symm_apply_apply, Category.assoc]
    change sectionsEquiv J j (y ≫ e.hom.hom.hom ≫ e.inv.hom.hom) = _
    erw [h1, Category.comp_id]
  · intro x
    change sectionsEquiv J j ((sectionsEquiv H j).symm x ≫ e.inv.hom.hom) ≫ f.hom.hom = _
    rw [← sections_comp, Category.assoc]
    change sectionsEquiv H j ((sectionsEquiv H j).symm x ≫ e.inv.hom.hom ≫ e.hom.hom.hom) = _
    erw [h2, Category.comp_id, MulEquiv.apply_symm_apply]

variable [Smooth J.X.hom] [Smooth H.X.hom]

/-- Compatibility of a natural transformation on framed torsor classes with
change of group on the trivial torsors. -/
def IsLoopMap (f : J ⟶ H) (p : grassmannian (k := CommRingCat.of K) J ⟶
      grassmannian (k := CommRingCat.of K) H) : Prop :=
  ∀ (A : CommAlgCat.{u} K) (g : puncturedSpec (k := CommRingCat.of K) A ⟶ J.X),
    p.app A (Quotient.mk _ (ofLoop (k := CommRingCat.of K) J (A := A) g)) =
      Quotient.mk _ (ofLoop (k := CommRingCat.of K) H (A := A) (g ≫ f.hom.hom))

theorem IsLoopMap.surjective_of_cosets {f : J ⟶ H}
    {p : grassmannian (k := CommRingCat.of K) J ⟶
      grassmannian (k := CommRingCat.of K) H}
    (hp : IsLoopMap f p)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
    (A : CommAlgCat.{u} K) (hc : Function.Surjective (ofCoset (k := CommRingCat.of K) H A)) :
    Function.Surjective (p.app A) := by
  intro x
  obtain ⟨c, rfl⟩ := hc x
  induction c using Quotient.inductionOn with
  | _ g =>
    obtain ⟨y, hy⟩ := (bijective_loops f hf A).surjective g
    exact ⟨_, (hp A y).trans
      (congrArg (fun z => Quotient.mk _ (ofLoop (k := CommRingCat.of K) H (A := A) z)) hy)⟩

/-- Surjectivity on geometric points via the field comparison for the target. -/
theorem IsLoopMap.surjective [IsAffineHom H.X.hom] {f : J ⟶ H}
    {p : grassmannian (k := CommRingCat.of K) J ⟶
      grassmannian (k := CommRingCat.of K) H} (hp : IsLoopMap f p)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
    (hc : FieldCosetComparisonStatement.{u}) (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] :
    Function.Surjective (p.app (CommAlgCat.of K L)) :=
  hp.surjective_of_cosets hf _ (hc (k := CommRingCat.of K) H L (.inl inferInstance)).surjective

end Langlands.GroupScheme.Loop
