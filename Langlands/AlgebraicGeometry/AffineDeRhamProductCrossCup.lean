import Langlands.AlgebraicGeometry.AffineDeRhamProductCupTerms
import Langlands.AlgebraicGeometry.AffineDeRhamTotalComparison

/-! # The tensor product comparison on degree-one cochains -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite HomologicalComplex
open Langlands.Cohomology.ModuleComplex
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

section DegreeOne

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) (U : Scheme.AffineOpenCover.{u} X)

private lemma cochainMap_cancel_iso {F G : (X.Opens)ᵒᵖ ⥤ ModuleCat.{u} R} (e : F ≅ G) (p : ℕ)
    (c : Cochains U G p) : cochainMap U e.hom p (cochainMap U e.inv p c) = c := by
  funext σ
  simp only [cochainMap_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id,
    NatTrans.id_app, ConcreteCategory.id_apply]

/-- The degree-one inverse comparison includes the function and form summands
after applying the inverse form isomorphisms to their cochains. -/
lemma exteriorOneShortComplexIso_inv_τ₂ (x : C1 f U) :
    (exteriorOneShortComplexIso f U).inv.τ₂ x =
      (exteriorCechBicomplex f U).ιTotal up 1 0 1 rfl
        (cochainMap U (exteriorFormsZeroIso f).inv 1 x.1) +
      (exteriorCechBicomplex f U).ιTotal up 0 1 1 rfl
        (cochainMap U (exteriorFormsOneIso f).inv 0 x.2) := by
  let e := (ShortComplex.π₂ (C := ModuleCat.{u} R)).mapIso (exteriorOneShortComplexIso f U)
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  change e.hom (e.inv x) = e.hom (_ + _)
  have he : e.hom (e.inv x) = x := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  rw [he, map_add]
  have h₀ := ConcreteCategory.congr_hom (exteriorOneShortComplexIso_ι₁₀ f U)
    (cochainMap U (exteriorFormsZeroIso f).inv 1 x.1)
  have h₁ := ConcreteCategory.congr_hom (exteriorOneShortComplexIso_ι₀₁ f U)
    (cochainMap U (exteriorFormsOneIso f).inv 0 x.2)
  change _ = ((cochainMap U (exteriorFormsZeroIso f).hom 1
    (cochainMap U (exteriorFormsZeroIso f).inv 1 x.1), 0) : C1 f U) at h₀
  change _ = ((0, cochainMap U (exteriorFormsOneIso f).hom 0
    (cochainMap U (exteriorFormsOneIso f).inv 0 x.2)) : C1 f U) at h₁
  rw [cochainMap_cancel_iso U] at h₀ h₁
  exact (Prod.ext (add_zero _).symm (zero_add _).symm).trans (congrArg₂ (· + ·) h₀ h₁).symm

end DegreeOne

section CrossCup

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀]

local notation "K" => exteriorCechBicomplex πX U
local notation "L" => exteriorCechBicomplex πY V
local notation "W" => productAffineCover hP U V

/-- Include the tensor of two explicit degree-one cochains in the tensor
of the homogeneous totals. -/
def tensorDegreeOneCochain (x : C1 πX U) (y : C1 πY V) : (tensorOfTotals K L).X 2 :=
  ιMapBifunctor ((K).total up) ((L).total up) (curriedTensor (ModuleCat.{u} R)) up 1 1 2 rfl
    ((exteriorOneShortComplexIso πX U).inv.τ₂ x ⊗ₜ[R]
      (exteriorOneShortComplexIso πY V).inv.τ₂ y)

/-- The degree-two product comparison in the explicit cochain coordinates. -/
def productTensorToOrdinary :
    (tensorOfTotals K L).X 2 →ₗ[R] C2 πP (W) :=
  (exteriorTwoShortComplexIso πP (W)).hom.τ₂.hom.comp
    (productTensorToAffineCover hπ hP U V 2)

private lemma four_terms_to_components {M N P' : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P'] (a : M) (b c : N) (d : P') :
    ((a, 0, 0) : M × N × P') + (0, b, 0) + (-(0, c, 0) + (0, 0, d)) = (a, b - c, d) := by
  simp [Prod.add_def, Prod.neg_mk, sub_eq_add_neg]

/-- On the tensor of two degree-one cochains, the product comparison is
the geometric cross cup along the two projections. -/
theorem productTensorToOrdinary_tensorDegreeOneCochain (x : C1 πX U) (y : C1 πY V) :
    productTensorToOrdinary hπ hP U V (tensorDegreeOneCochain U V x y) =
      cupOneCochain πP (W) (productFstC1 hπ hP U V x) (productSndC1 hπ hP U V y) := by
  let x₀ := cochainMap U (exteriorFormsZeroIso πX).inv 1 x.1
  let x₁ := cochainMap U (exteriorFormsOneIso πX).inv 0 x.2
  let y₀ := cochainMap V (exteriorFormsZeroIso πY).inv 1 y.1
  let y₁ := cochainMap V (exteriorFormsOneIso πY).inv 0 y.2
  have hsplit : tensorDegreeOneCochain U V x y =
      tensorTotalInclusion K L 1 1 0 0 2 rfl x₀ y₀ +
        tensorTotalInclusion K L 1 0 0 1 2 rfl x₀ y₁ +
        (tensorTotalInclusion K L 0 1 1 0 2 rfl x₁ y₀ +
          tensorTotalInclusion K L 0 0 1 1 2 rfl x₁ y₁) := by
    unfold tensorDegreeOneCochain
    rw [exteriorOneShortComplexIso_inv_τ₂, exteriorOneShortComplexIso_inv_τ₂,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
    simp only [map_add]
    rfl
  rw [hsplit]
  change (exteriorTwoShortComplexIso πP (W)).hom.τ₂.hom
    (productTensorToAffineCover hπ hP U V 2 (_ + _ + (_ + _))) = _
  simp only [map_add, productTensorToAffineCover_ι_tmul]
  simp only [Nat.mul_zero, Nat.mul_one, pow_zero, pow_one, one_smul, neg_one_smul, map_neg]
  rw [exteriorTwoShortComplexIso_ι₂₀, exteriorTwoShortComplexIso_ι₁₁,
    exteriorTwoShortComplexIso_ι₁₁, exteriorTwoShortComplexIso_ι₀₂]
  have h := (productCrossCupCochain hπ hP U V x₀ x₁ y₀ y₁).symm
  dsimp only [x₀, x₁, y₀, y₁] at h
  rw [cochainMap_cancel_iso U, cochainMap_cancel_iso U,
    cochainMap_cancel_iso V, cochainMap_cancel_iso V, Prod.eta, Prod.eta] at h
  exact (four_terms_to_components _ _ _ _).trans h

end CrossCup

end Langlands.AlgebraicGeometry.AffineCechDeRham
