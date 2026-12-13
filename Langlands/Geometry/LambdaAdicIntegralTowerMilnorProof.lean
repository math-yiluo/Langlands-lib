import Langlands.Geometry.LambdaAdicIntegralTowerMilnor
import Langlands.Geometry.LambdaAdicIntegralCohomologyExt
import WeilConjectures.Algebra.Homology.DerivedCategory.Ext.TowerLimitIso
import WeilConjectures.CategoryTheory.ModuleObjects.SequentialLimitEpi
import WeilConjectures.AlgebraicGeometry.ProEtale.RepleteAddCommGrp
import WeilConjectures.Mathlib.CategoryTheory.CofilteredSystem

/-! # The projection comparison for towers with finite integral cohomology -/

universe u v w
set_option autoImplicit false

namespace Langlands.Geometry.LambdaAdicRealization
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Abelian

/-- The projections jointly detect classes in a limit of an epimorphic tower
if the Ext groups of the levels are finite in the preceding degree. -/
private theorem ext_tower_separated {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] [HasDerivedCategory C] [HasKInjectiveResolutions C]
    [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C]
    (hrep : EpiπAppZeroOfEpi C) (A : C) (D : ℕᵒᵖ ⥤ C)
    (he : ∀ n : ℕ, Epi (D.map (homOfLE n.le_succ).op))
    (hf : ∀ (n : ℕ) (j : ℕ), Finite (Ext.{w} A (D.obj (op n)) j))
    (i : ℕ) (x : Ext.{w} A (limit D) i)
    (hx : ∀ n : ℕ, x.comp (Ext.mk₀ (limit.π D (op n))) (add_zero i) = 0) : x = 0 := by
  cases i with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    have h : f = 0 := by
      refine limit.hom_ext fun n ↦ ?_
      rw [zero_comp]
      apply (Ext.mk₀_bijective _ _).1
      rw [Ext.mk₀_zero, ← Ext.mk₀_comp_mk₀]
      exact hx n.unop
    rw [h, Ext.mk₀_zero]
  | succ q =>
    let : CountableAB4Star C := .of_epi_π_app_zero hrep
    let (n : ℕ) : Finite (Ext.{w} A (D.obj (op n)) q) := hf n q
    refine Ext.eq_zero_of_isLimit_tower A
      (fun _ hP t ht ↦ epi_one_sub_of_epiπAppZeroOfEpi hrep he hP t ht)
      (limit.isLimit D) (q := q) (fun y ↦ ?_) x hx
    exact AddCommGroup.exists_sub_map_succ_eq_of_finite
      (G := fun n ↦ Ext.{w} A (D.obj (op n)) q)
      (fun n ↦ (Ext.mk₀ (D.map (homOfLE n.le_succ).op)).postcomp A (add_zero q)) y

/-- Transport the Ext comparison to module-valued functors via natural additive
identifications. The comparison map itself is induced by the projections. -/
private theorem isIso_post_of_ext_tower {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] [HasDerivedCategory C] [HasKInjectiveResolutions C]
    [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C] (hrep : EpiπAppZeroOfEpi C)
    {R : Type w} [CommRing R] (A : C) (H : ℕ → C ⥤ ModuleCat.{w} R)
    (e : ∀ (q : ℕ) (N : C), (H q).obj N ≃+ Ext.{w} A N q)
    (nat : ∀ (q : ℕ) {N N' : C} (f : N ⟶ N') (x : (H q).obj N),
      e q N' ((H q).map f x) = (e q N x).comp (Ext.mk₀ f) (add_zero q))
    (D : ℕᵒᵖ ⥤ C) (he : ∀ n : ℕ, Epi (D.map (homOfLE n.le_succ).op))
    (hf : ∀ (n : ℕᵒᵖ) (j : ℕ), Finite ((H j).obj (D.obj n))) (i : ℕ) :
    IsIso (limit.post D (H i)) := by
  let : CountableAB4Star C := .of_epi_π_app_zero hrep
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · change Function.Injective (limit.post D (H i)).hom
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    apply (e i _).injective
    rw [map_zero]
    refine ext_tower_separated hrep A D he (fun n q ↦ ?_) i _ (fun n ↦ ?_)
    · have := hf (op n) q
      exact Finite.of_equiv _ (e q (D.obj (op n))).toEquiv
    · rw [← nat, ← limit.post_π, ModuleCat.comp_apply, hx, map_zero, map_zero]
  · intro y
    let z (n : ℕ) : Ext.{w} A (D.obj (op n)) i :=
      e i _ (limit.π (D ⋙ H i) (op n) y)
    have hz (n : ℕ) : (z (n + 1)).comp (Ext.mk₀ (D.map (homOfLE n.le_succ).op))
        (add_zero i) = z n := by
      unfold z
      rw [← nat, ← ModuleCat.comp_apply]
      exact congrArg (e i _) (ConcreteCategory.congr_hom
        (limit.w (D ⋙ H i) (homOfLE n.le_succ).op) y)
    obtain ⟨x, hx⟩ := Ext.exists_comp_eq_of_isLimit_tower A
      (fun _ hP t ht ↦ epi_one_sub_of_epiπAppZeroOfEpi hrep he hP t ht)
      (limit.isLimit D) z hz
    refine ⟨(e i _).symm x, Concrete.limit_ext (D ⋙ H i) _ _ fun n ↦ ?_⟩
    apply (e i (D.obj n)).injective
    rw [← ModuleCat.comp_apply, limit.post_π, nat, AddEquiv.apply_symm_apply]
    exact hx n.unop

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.ProEtale.CondensedRing
attribute [local instance 30000] cohomologyPullbackReductionDerived

set_option maxHeartbeats 800000 in
/-- The canonical limit comparison in all nonnegative degrees. -/
theorem integralTowerMilnor : IntegralTowerMilnorStatement.{u} := by
  intro Ω _ _ ℓ _ _ _ 𝒪 K _ _ _ P X D he H hf i
  have hrep : EpiπAppZeroOfEpi (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (integralRing P X.base.left)) :=
    Mod.epiπAppZeroOfEpi Scheme.ProEt.epi_π_app_zero_of_epi_addCommGrpCat
  exact isIso_post_of_ext_tower hrep (Mod.regular (integralRing P X.base.left)) H
    (integralPushforwardCohomologyExtEquiv P X)
    (fun q _ _ f x ↦ integralPushforwardCohomologyExtEquiv_naturality P X q f x) D he hf i

#check @integralTowerMilnor
#print axioms integralTowerMilnor
end Langlands.Geometry.LambdaAdicRealization
