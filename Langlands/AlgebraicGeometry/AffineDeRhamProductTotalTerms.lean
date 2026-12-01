import Langlands.AlgebraicGeometry.AffineDeRhamAlexanderWhitney
import Langlands.AlgebraicGeometry.AffineDeRhamProductCochains
import Langlands.Cohomology.ModuleComplex.TensorTotalCochainCoordinates

/-! # Regrouping the tensor and product total cochains -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open Langlands.Cohomology Langlands.Cohomology.ModuleComplex HomologicalComplex
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 750000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀]


local notation "U₁" => coverPreimages p₁ U
local notation "V₂" => coverPreimages p₂ V

local notation "K" => exteriorCechBicomplex πX U
local notation "L" => exteriorCechBicomplex πY V
local notation "B" => biCechExteriorBicomplex U₁ V₂ πP

private abbrev row (m : ℕ) :=
  Bicosimplicial.bicomplex (Cech.productCosimplicial U₁ V₂ (exteriorForms πP m))

local notation "CechRow" => row (p₁ := p₁) (p₂ := p₂) (πP := πP) U V

private abbrev rowTotalEquiv (k m : ℕ) : ((B).X k).X m ≃ₗ[R] ((CechRow m).total up).X k :=
  LinearEquiv.refl _ _

local notation "RowEquiv" => rowTotalEquiv (p₁ := p₁) (p₂ := p₂) (πP := πP) U V

private abbrev formTensorFamily (p q m : ℕ) (b : TotalCochainIndex m) :=
  ((K).X p).X b.1.1 ⊗[R] ((L).X q).X b.1.2

private def productFormCoordinates (p q m : ℕ) :
    Cech.BiModuleCochains U₁ V₂ (exteriorForms πP m) p q ≃ₗ[R]
      ∀ b : TotalCochainIndex m, formTensorFamily (πX := πX) (πY := πY) U V p q m b := by
  let := finiteTotalCochainIndex m
  let := Fintype.ofFinite (TotalCochainIndex m)
  exact (exteriorBiCochainProductEquiv hπ hP U V p q m).symm.trans
    (DirectSum.linearEquivFunOnFintype R (TotalCochainIndex m)
      (formTensorFamily (πX := πX) (πY := πY) U V p q m))

private lemma productFormCoordinates_product (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    productFormCoordinates hπ hP U V p q (a + b)
      (exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y)) =
      Pi.single (M := formTensorFamily (πX := πX) (πY := πY) U V p q (a + b))
        ⟨(a, b), rfl⟩ (x ⊗ₜ[R] y) := by
  rw [← exteriorBiCochainProductEquiv_lof_tmul, productFormCoordinates, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  erw [DirectSum.linearEquivFunOnFintype_lof]

/-- The degreewise comparison from the tensor of the two de Rham totals
to the independent-tuple product total. -/
def productTensorCochainEquiv (n : ℕ) :
    (mapBifunctor (exteriorCechTotal πX U) (exteriorCechTotal πY V)
      (curriedTensor (ModuleCat.{u} R)) up).X n ≃ₗ[R]
      ((B).total up).X n :=
  tensorToIteratedTotalEquiv K L B CechRow RowEquiv (productFormCoordinates hπ hP U V) n

private abbrev cochainIndex {n : ℕ} (p q : ℕ) (h : p + q = n) : TotalCochainIndex n :=
  ⟨(p, q), h⟩

variable (p₁ p₂ πP) in
/-- Inclusion of two Čech degrees and one form degree in the
independent-tuple product total. -/
abbrev ιBiCechExterior (p q m n : ℕ) (h : p + q + m = n) :
    ((CechRow m).X p).X q ⟶ ((B).total up).X n :=
  iteratedTotalCochainInclusion B CechRow RowEquiv n (cochainIndex (p + q) m h)
    (cochainIndex p q rfl)

/-- On an included pure tensor the comparison is the exterior product
of the factor tuple cochains, with the degree interchange sign. -/
lemma productTensorCochainEquiv_ι_tmul (p q a b n : ℕ) (h : p + a + (q + b) = n)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    productTensorCochainEquiv hπ hP U V n (ιMapBifunctor (exteriorCechTotal πX U)
      (exteriorCechTotal πY V) (curriedTensor (ModuleCat.{u} R)) up (p + a) (q + b) n h
      ((K).ιTotal up p a (p + a) rfl x ⊗ₜ[R] (L).ιTotal up q b (q + b) rfl y)) =
      (-1 : R) ^ (a * q) • ιBiCechExterior p₁ p₂ πP U V p q (a + b) n (by omega)
        (exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y)) :=
  tensorToIteratedTotalEquiv_ι_tmul K L B CechRow RowEquiv (productFormCoordinates hπ hP U V)
    p q a b n h x y (exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y))
    (productFormCoordinates_product hπ hP U V p q a b x y)

end Langlands.AlgebraicGeometry.AffineCechDeRham
