import Langlands.AlgebraicGeometry.AffineDeRhamProductTotalDifferential
import Langlands.AlgebraicGeometry.AffineDeRhamAlexanderWhitneyH2
import Langlands.Cohomology.ModuleComplex.TensorTotalComparison

/-! # The comparison in degree-two de Rham cohomology -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Cohomology Langlands.Cohomology.ModuleComplex AlgebraicTopology
open scoped Simplicial TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀]


local notation "K" => exteriorCechBicomplex πX U
local notation "L" => exteriorCechBicomplex πY V
local notation "B" => biCechExteriorBicomplex (coverPreimages p₁ U) (coverPreimages p₂ V) πP

local notation "incl" => ιBiCechExterior p₁ p₂ πP U V
local notation "productCochain" => exteriorBiCochainProduct hπ hP U V
local notation "C" => productCechForms p₁ p₂ πP U V
local notation "diffForms" => productCechFormsDifferential p₁ p₂ πP U V

private abbrev factorProduct (p q a b : ℕ) :
    ((K).X p).X a ⊗[R] ((L).X q).X b →ₗ[R] ((C (a + b)).X p).X q :=
  productCochain p q a b

local notation "mul" => factorProduct hπ hP U V
local notation "product" => cochainProductToTotal K L (HomologicalComplex₂.total B up) C incl mul

/-- The regrouping commutes with the total differential through degree
two, where all the differentials are the actual exterior derivatives. -/
theorem productTensorCochainEquiv_d (n : ℕ) (hn : n ≤ 2) :
    (tensorOfTotals K L).d n (n + 1) ≫ (productTensorCochainEquiv hπ hP U V (n + 1)).toModuleIso.hom =
      (productTensorCochainEquiv hπ hP U V n).toModuleIso.hom ≫ ((B).total up).d n (n + 1) := by
  refine tensorTotalComparison_comm K L ((B).total up) product n
    (productTensorCochainEquiv hπ hP U V n) (productTensorCochainEquiv hπ hP U V (n + 1)) ?_ ?_ ?_
  · intro p q a b h x y
    exact productTensorCochainEquiv_ι_tmul hπ hP U V p q a b n h x y
  · intro p q a b h x y
    exact productTensorCochainEquiv_ι_tmul hπ hP U V p q a b (n + 1) h x y
  · intro p q a b h x y
    refine cochainProductToTotal_d K L ((B).total up) C incl diffForms mul
      (ιBiCechExterior_d U V) p q a b n h (by omega) x y ?_ ?_ ?_
    · have hK : (((K).d p (p + 1)).f a) =
          ((moduleCechComplex U).obj (exteriorForms πX a)).d p (p + 1) := rfl
      erw [hK]
      unfold factorProduct
      have hleft := productCechForms_d_left hπ hP U V p q a b x y
      simp only [cosimplicialExteriorProduct, SimplexCategory.len_mk] at hleft
      convert hleft using 1
    · have hL : (((L).d q (q + 1)).f b) =
          ((moduleCechComplex V).obj (exteriorForms πY b)).d q (q + 1) := rfl
      erw [hL]
      unfold factorProduct
      have hright := productCechForms_d_right hπ hP U V p q a b x y
      simp only [cosimplicialExteriorProduct, SimplexCategory.len_mk] at hright
      convert hright using 1
    · have hx := ConcreteCategory.congr_hom (exteriorCechBicomplex_vertical πX U p a (by omega)) x
      have hy := ConcreteCategory.congr_hom (exteriorCechBicomplex_vertical πY V q b (by omega)) y
      erw [hx, hy]
      exact productCechForms_d_form hπ hP U V p q a b (by omega) x y

/-- The regrouped total complexes agree on the terms computing degree-two cohomology. -/
def productTensorTotalShortIso :
    (tensorOfTotals K L).sc' 1 2 3 ≅ ((B).total up).sc' 1 2 3 :=
  ShortComplex.isoMk
    (productTensorCochainEquiv hπ hP U V 1).toModuleIso
    (productTensorCochainEquiv hπ hP U V 2).toModuleIso
    (productTensorCochainEquiv hπ hP U V 3).toModuleIso
    (productTensorCochainEquiv_d hπ hP U V 1 (by decide)).symm
    (productTensorCochainEquiv_d hπ hP U V 2 (by decide)).symm

/-- The two regrouped total complexes have isomorphic cycles in degree two. -/
def productTensorTotalCyclesTwoIso :
    (tensorOfTotals K L).cycles 2 ≅ ((B).total up).cycles 2 :=
  (tensorOfTotals K L).cyclesIsoSc' 1 2 3 (by simp) (by simp) ≪≫
    ShortComplex.cyclesMapIso (productTensorTotalShortIso hπ hP U V) ≪≫
    (((B).total up).cyclesIsoSc' 1 2 3 (by simp) (by simp)).symm

/-- The two regrouped total complexes have isomorphic cohomology in degree two. -/
def productTensorTotalH2Iso :
    (tensorOfTotals K L).homology 2 ≅ ((B).total up).homology 2 :=
  (tensorOfTotals K L).homologyIsoSc' 1 2 3 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (productTensorTotalShortIso hπ hP U V) ≪≫
    (((B).total up).homologyIsoSc' 1 2 3 (by simp) (by simp)).symm

@[reassoc]
lemma productTensorTotalCyclesTwoIso_iCycles :
    (productTensorTotalCyclesTwoIso hπ hP U V).hom ≫ ((B).total up).iCycles 2 =
      (tensorOfTotals K L).iCycles 2 ≫ (productTensorCochainEquiv hπ hP U V 2).toModuleIso.hom := by
  simp only [productTensorTotalCyclesTwoIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  change ((tensorOfTotals K L).cyclesIsoSc' 1 2 3 (by simp) (by simp)).hom ≫
      ShortComplex.cyclesMap (productTensorTotalShortIso hπ hP U V).hom ≫
        (((B).total up).sc' 1 2 3).iCycles = _
  rw [ShortComplex.cyclesMap_i, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  rfl

@[reassoc]
lemma productTensorTotalH2Iso_homologyπ :
    (tensorOfTotals K L).homologyπ 2 ≫ (productTensorTotalH2Iso hπ hP U V).hom =
      (productTensorTotalCyclesTwoIso hπ hP U V).hom ≫ ((B).total up).homologyπ 2 := by
  simp only [productTensorTotalH2Iso, productTensorTotalCyclesTwoIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, HomologicalComplex.π_homologyIsoSc'_hom_assoc]
  let e := productTensorTotalShortIso hπ hP U V
  change ((tensorOfTotals K L).cyclesIsoSc' 1 2 3 (by simp) (by simp)).hom ≫
    ((tensorOfTotals K L).sc' 1 2 3).homologyπ ≫ ShortComplex.homologyMap e.hom ≫
      (((B).total up).homologyIsoSc' 1 2 3 (by simp) (by simp)).inv = _
  rw [ShortComplex.homologyπ_naturality_assoc, HomologicalComplex.π_homologyIsoSc'_inv]
  rfl

/-- The degree-two cohomology of the tensor of the factor de Rham
complexes identifies with the actual de Rham cohomology on the product
cover under the Alexander–Whitney hypothesis. -/
def productTensorH2Iso [Smooth πP] [IsSeparated πP]
    (hAW : Bicosimplicial.AlexanderWhitneyLowDegreeQuasiIsoStatement.{u, u}) :
    (tensorOfTotals K L).homology 2 ≅ ModuleCat.of R (H2 πP (productAffineCover hP U V)) :=
  productTensorTotalH2Iso hπ hP U V ≪≫ biCechExteriorProductH2Iso hP U V πP hAW

end Langlands.AlgebraicGeometry.AffineCechDeRham
