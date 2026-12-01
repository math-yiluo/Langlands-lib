import Langlands.AlgebraicGeometry.AffineDeRhamExteriorPresheaves
import Langlands.Cohomology.CechBicosimplicial
import Langlands.Cohomology.ModuleComplex.TensorSignsUpNat
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.TotalComplex

/-! # The relative Čech–de Rham bicomplex in low form degrees -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicTopology Langlands.Cohomology
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 768
set_option maxHeartbeats 600000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) (U : Scheme.AffineOpenCover.{u} X)

private def boundedExteriorD (n : ℕ) : exteriorForms f n ⟶ exteriorForms f (n + 1) :=
  if h : n ≤ 2 then exteriorDifferential f n h else 0

private lemma boundedExteriorD_comp (n : ℕ) :
    boundedExteriorD f n ≫ boundedExteriorD f (n + 1) = 0 := by
  by_cases h : n + 1 ≤ 2
  · rw [boundedExteriorD, dite_eq_left (show n ≤ 2 by omega), boundedExteriorD, dite_eq_left h]
    apply NatTrans.ext
    funext W
    exact NatTrans.congr_app (exteriorFormDifferential_comp R n h) ((sectionAlgebras f).obj W)
  · rw [show boundedExteriorD f (n + 1) = 0 by rw [boundedExteriorD, dite_eq_right h], comp_zero]

/-- The section-algebra de Rham presheaves, with the first three exterior
differentials and zero differentials in higher degrees. -/
def exteriorPresheafComplex : CochainComplex ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) ℕ :=
  CochainComplex.of (exteriorForms f) (boundedExteriorD f) (boundedExteriorD_comp f)

lemma exteriorPresheafComplex_d (n : ℕ) (hn : n ≤ 2) :
    (exteriorPresheafComplex f).d n (n + 1) = exteriorDifferential f n hn := by
  change CochainComplex.of.d (exteriorForms f) (boundedExteriorD f) n (n + 1) = _
  rw [CochainComplex.of_d, boundedExteriorD, dite_eq_left hn]

lemma exteriorPresheafComplex_d_of_gt (n : ℕ) (hn : 2 < n) :
    (exteriorPresheafComplex f).d n (n + 1) = 0 := by
  change CochainComplex.of.d (exteriorForms f) (boundedExteriorD f) n (n + 1) = _
  rw [CochainComplex.of_d, boundedExteriorD, dite_eq_right (not_le.mpr hn)]

/-- The cosimplicial module of Čech cochains as a functor of the presheaf. -/
def moduleCechCosimplicial {I : Type u} (W : I → X.Opens) :
    ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) ⥤ CosimplicialObject (ModuleCat.{u} R) where
  obj F := Cech.moduleCosimplicial W F
  map φ := Cech.moduleCosimplicialMap W φ
  map_id F := by
    apply NatTrans.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    rfl
  map_comp φ ψ := by
    apply NatTrans.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    rfl

/-- The alternating coface complex of an open family in base modules. -/
abbrev moduleCechComplexOfFamily {I : Type u} (W : I → X.Opens) :
    ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  moduleCechCosimplicial W ⋙ alternatingCofaceMapComplex (ModuleCat.{u} R)

/-- The alternating coface complex on the chart opens of an affine cover. -/
abbrev moduleCechComplex :=
  moduleCechComplexOfFamily (R := R) (coverOpens U)

lemma moduleCechComplex_d (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) (p : ℕ) :
    ((moduleCechComplex U).obj F).d p (p + 1) = ModuleCat.ofHom (cechD U F p) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext s
  let M := Cech.moduleCosimplicial (coverOpens U) F
  change ((AlternatingCofaceMapComplex.obj M).d p (p + 1)).hom x s = cechD U F p x s
  rw [show (AlternatingCofaceMapComplex.obj M).d p (p + 1) = AlternatingCofaceMapComplex.objD M p from
    CochainComplex.of_d (fun n => M.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD M) p, cechD_apply]
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul]
  let ev : Cochains U F (p + 1) →ₗ[R] F.obj (op (Cech.inter (coverOpens U) s)) := LinearMap.proj s
  change ev (∑ j : Fin (p + 2), (((-1 : ℤ) ^ (j : ℕ)) • (M.δ j).hom) x) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hδ : ⇑(SimplexCategory.δ j).toOrderHom = j.succAbove := rfl
  change ((-1 : ℤ) ^ (j : ℕ)) •
      Cech.restrictModule F (Cech.inter_le_comp s (SimplexCategory.δ j).toOrderHom)
        (x (s ∘ (SimplexCategory.δ j).toOrderHom)) = _
  rw [hδ]

lemma moduleCechComplex_map_f {F G : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R}
    (η : F ⟶ G) (p : ℕ) :
    ((moduleCechComplex U).map η).f p = ModuleCat.ofHom (cochainMap U η p) := rfl

instance {I : Type u} (W : I → X.Opens) :
    (moduleCechComplexOfFamily (R := R) W).PreservesZeroMorphisms where
  map_zero F G := by
    apply HomologicalComplex.hom_ext
    intro p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    rfl

/-- The module bicomplex of an open family with the Čech index first
and the form index second. -/
def exteriorCechBicomplexOfFamily {I : Type u} (W : I → X.Opens) :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  HomologicalComplex₂.flip
    (((moduleCechComplexOfFamily W).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (exteriorPresheafComplex f))

/-- The Čech–de Rham bicomplex on the opens of an affine cover. Its
total differential uses the Čech sign on the exterior differential. -/
abbrev exteriorCechBicomplex := exteriorCechBicomplexOfFamily f (coverOpens U)

lemma exteriorCechBicomplex_horizontal (p n : ℕ) :
    ((exteriorCechBicomplex f U).d p (p + 1)).f n =
      ModuleCat.ofHom (cechD U (exteriorForms f n) p) :=
  moduleCechComplex_d U (exteriorForms f n) p

lemma exteriorCechBicomplex_vertical (p n : ℕ) (hn : n ≤ 2) :
    ((exteriorCechBicomplex f U).X p).d n (n + 1) =
      ModuleCat.ofHom (cochainMap U (exteriorDifferential f n hn) p) := by
  change ((moduleCechComplex U).map ((exteriorPresheafComplex f).d n (n + 1))).f p = _
  rw [exteriorPresheafComplex_d f n hn, moduleCechComplex_map_f]

/-- The signed total complex of relative exterior form cochains. -/
abbrev exteriorCechTotal : CochainComplex (ModuleCat.{u} R) ℕ :=
  HomologicalComplex₂.total (exteriorCechBicomplex f U) (ComplexShape.up ℕ)

end Langlands.AlgebraicGeometry.AffineCechDeRham
