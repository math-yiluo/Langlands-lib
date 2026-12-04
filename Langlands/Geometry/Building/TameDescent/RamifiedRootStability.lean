import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension
import Langlands.Geometry.Building.KPRealDepthSubgroups

/-! # Galois stability of generated root subgroups under coefficient conjugation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building.KPApartmentData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (i : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "G_K" => baseChanged k K G
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i

private instance extendedAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

variable [Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k K)) i).hom.hom.left] {v : Kˣ → ℝ}
  (D : KPApartmentData
    (S := CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T)
    (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k K)) i) v)

/-- Let `T` be a commutative group scheme and `G` an affine group over `k`, and let
`i_K` be the monic base change of `i : T → G`. On a Galois-stable apartment for
`i_K` on which root function restriction is injective, the coefficient action
fixes every point. The constant-depth generated root subgroup is then carried
onto itself by coefficient conjugation. -/
theorem map_rationalConjugate_sharpFiltration_eq_of_fieldRestrict
    (hD : GaloisStable k K i D)
    (hinj : Function.Injective (fun y : D.Apartment =>
      RootFunctionFamily.fieldRestrict (k := k) y.val))
    (x : D.Apartment) (r : ℝ) (σ : K ≃ₐ[k] K) :
    (D.sharpFiltration x (fun _ => r)).map (rationalConjugate k K G σ).toMonoidHom =
      D.sharpFiltration x (fun _ => r) := by
  have hfix (τ : K ≃ₐ[k] K) :
      RootFunctionFamily.galoisAction k K T G τ x.val = x.val := by
    have hτ : galoisAction k K i D hD τ x = x :=
      hinj (RootFunctionFamily.fieldRestrict_galoisAction τ x.val)
    exact congrArg (fun y : D.Apartment => y.val) hτ
  have hmap (τ : K ≃ₐ[k] K) :
      (D.sharpFiltration x (fun _ => r)).map (rationalConjugate k K G τ).toMonoidHom ≤
        D.sharpFiltration x (fun _ => r) := by
    rw [sharpFiltration_eq_iSup, Subgroup.map_iSup]
    refine iSup_le fun a => ?_
    rintro _ ⟨g, hg, rfl⟩
    have h := (rationalConjugate_mem_rootFiltration_iff k K i τ x.val a.1 r g).mpr hg
    rw [hfix τ] at h
    exact le_iSup (fun α : relativeRoots i_K => D.filtration x α.1 r)
      (galoisRootAction k K i τ a) h
  refine le_antisymm (hmap σ) ?_
  intro g hg
  refine ⟨rationalConjugate k K G σ⁻¹ g, hmap σ⁻¹ ⟨g, hg, rfl⟩, ?_⟩
  change rationalConjugate k K G σ (rationalConjugate k K G σ⁻¹ g) = g
  rw [← rationalConjugate_mul, mul_inv_cancel, rationalConjugate_one]

/-- For a commutative group scheme `T` and an affine group `G` over `k` with a map
`i : T → G` whose base change to `K` is monic, consider a Galois-stable apartment
for the base change on which restriction of root functions is injective. Then
coefficient conjugation carries every constant-depth generated root subgroup onto
itself. -/
def GaloisStableSharpFiltrationStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] (i : T.toGrp ⟶ G)
    [Mono (CategoryTheory.Functor.map
      (GroupScheme.baseChange (algebraBaseMap k K)) i).hom.hom.left]
    (v : Kˣ → ℝ)
    (D : KPApartmentData
      (S := CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T)
      (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k K)) i) v),
    GaloisStable k K i D →
    Function.Injective (fun y : D.Apartment => RootFunctionFamily.fieldRestrict (k := k) y.val) →
    ∀ (x : D.Apartment) (r : ℝ) (σ : K ≃ₐ[k] K),
      (D.sharpFiltration x (fun _ => r)).map (rationalConjugate k K G σ).toMonoidHom =
        D.sharpFiltration x (fun _ => r)

theorem galoisStableSharpFiltration : GaloisStableSharpFiltrationStatement.{u} := by
  intro k K _ _ _ T G _ i _ v D hD hinj x r σ
  exact map_rationalConjugate_sharpFiltration_eq_of_fieldRestrict i D hD hinj x r σ

end Langlands.Geometry.Building.KPApartmentData
