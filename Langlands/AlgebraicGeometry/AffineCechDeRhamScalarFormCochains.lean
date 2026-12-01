import Langlands.AlgebraicGeometry.AffineCechDeRhamChangeOfCoefficients
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarFunctionCochains
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroPullback

/-! # Scalar extension of relative forms on affine Čech cochains -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (T : Type u) [CommRing T] [Algebra R T] (U : Scheme.AffineOpenCover.{u} X)

local notation "f'" => scalarStructure f T
local notation "U'" => scalarAffineCover f T U

/-- The actual section-ring map on the intersection given by a tuple of charts. -/
abbrev scalarTupleMap {p : ℕ} (σ : Fin (p + 1) → U.I₀) :
    (tupleSections f U σ : Type u) →+* (tupleSections f' U' σ : Type u) :=
  scalarSectionMap f T _ _ (inter_scalarAffineCover f T U σ).le

lemma scalarTupleMap_commutes {p : ℕ} (σ : Fin (p + 1) → U.I₀) (r : R) :
    scalarTupleMap f T U σ (algebraMap R (tupleSections f U σ) r) =
      algebraMap T (tupleSections f' U' σ) (algebraMap R T r) :=
  scalarSectionMap_commutes f T _ _ _ r

/-- Restricting along a subtuple commutes with the scalar section-ring map. -/
lemma scalarTupleMap_restrict {p q : ℕ} (τ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) :
    (restrictSections f' U' τ θ).toRingHom.comp (scalarTupleMap f T U (τ ∘ θ)) =
      (scalarTupleMap f T U τ).comp (restrictSections f U τ θ).toRingHom := by
  let g := scalarProjection f T
  let V := inter (coverOpens U) (τ ∘ θ)
  let W := inter (coverOpens U) τ
  let V' := inter (coverOpens U') (τ ∘ θ)
  let W' := inter (coverOpens U') τ
  have D : (g.appLE V V' (inter_scalarAffineCover f T U (τ ∘ θ)).le) ≫
      (scalarScheme f T).presheaf.map (homOfLE (inter_le_comp (U := coverOpens U') τ θ)).op =
      X.presheaf.map (homOfLE (inter_le_comp (U := coverOpens U) τ θ)).op ≫
        (g.appLE W W' (inter_scalarAffineCover f T U τ).le) := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  exact congrArg CommRingCat.Hom.hom D

private abbrev tupleOneFormMap {p : ℕ} (σ : Fin (p + 1) → U.I₀) :=
  mapOneAcross (scalarTupleMap f T U σ) (scalarTupleMap_commutes f T U σ)

private abbrev tupleTwoFormMap {p : ℕ} (σ : Fin (p + 1) → U.I₀) :=
  mapTwoAcross (scalarTupleMap f T U σ) (scalarTupleMap_commutes f T U σ)

private lemma map_smul_coefficients {p : ℕ} (σ : Fin (p + 1) → U.I₀)
    {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module T N] [Module (tupleSections f U σ) M] [Module (tupleSections f' U' σ) N]
    [IsScalarTower R (tupleSections f U σ) M] [IsScalarTower T (tupleSections f' U' σ) N]
    (h : M →ₛₗ[scalarTupleMap f T U σ] N) (r : R) (x : M) :
    h (r • x) = (algebraMap R T r) • h x := by
  rw [← IsScalarTower.algebraMap_smul (tupleSections f U σ) r, h.map_smulₛₗ,
    scalarTupleMap_commutes, IsScalarTower.algebraMap_smul]

/-- Semilinear pullback on Čech one-form cochains. -/
def scalarPullOneForms (p : ℕ) : Cochains U (oneForms f) p →ₛₗ[algebraMap R T]
    Cochains U' (oneForms f') p where
  toFun z σ := tupleOneFormMap f T U σ (z σ)
  map_add' z w := funext fun σ => (tupleOneFormMap f T U σ).map_add (z σ) (w σ)
  map_smul' r z := funext fun σ => map_smul_coefficients f T U σ (tupleOneFormMap f T U σ) r (z σ)

/-- Semilinear pullback on Čech two-form cochains. -/
def scalarPullTwoForms (p : ℕ) : Cochains U (twoForms f) p →ₛₗ[algebraMap R T]
    Cochains U' (twoForms f') p where
  toFun z σ := tupleTwoFormMap f T U σ (z σ)
  map_add' z w := funext fun σ => (tupleTwoFormMap f T U σ).map_add (z σ) (w σ)
  map_smul' r z := funext fun σ => map_smul_coefficients f T U σ (tupleTwoFormMap f T U σ) r (z σ)

@[simp]
lemma scalarPullOneForms_apply (p : ℕ) (z : Cochains U (oneForms f) p) (σ) :
    scalarPullOneForms f T U p z σ = tupleOneFormMap f T U σ (z σ) := rfl

@[simp]
lemma scalarPullTwoForms_apply (p : ℕ) (z : Cochains U (twoForms f) p) (σ) :
    scalarPullTwoForms f T U p z σ = tupleTwoFormMap f T U σ (z σ) := rfl

/-- Scalar pullback on one-forms commutes with the alternating restrictions. -/
lemma scalarPullOneForms_cechD (p : ℕ) (z : Cochains U (oneForms f) p) :
    scalarPullOneForms f T U (p + 1) (cechD U (oneForms f) p z) =
      cechD U' (oneForms f') p (scalarPullOneForms f T U p z) := by
  funext τ
  rw [scalarPullOneForms_apply, cechD_apply, cechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  apply congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·)
  exact (mapOneAcross_natural _ (scalarTupleMap_commutes f T U (τ ∘ i.succAbove)) _
    (scalarTupleMap_commutes f T U τ) (restrictSections f U τ i.succAbove)
    (restrictSections f' U' τ i.succAbove) (scalarTupleMap_restrict f T U τ i.succAbove)
    (z (τ ∘ i.succAbove))).symm

/-- Scalar pullback on two-forms commutes with the alternating restrictions. -/
lemma scalarPullTwoForms_cechD (p : ℕ) (z : Cochains U (twoForms f) p) :
    scalarPullTwoForms f T U (p + 1) (cechD U (twoForms f) p z) =
      cechD U' (twoForms f') p (scalarPullTwoForms f T U p z) := by
  funext τ
  rw [scalarPullTwoForms_apply, cechD_apply, cechD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  apply congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·)
  exact (mapTwoAcross_natural _ (scalarTupleMap_commutes f T U (τ ∘ i.succAbove)) _
    (scalarTupleMap_commutes f T U τ) (restrictSections f U τ i.succAbove)
    (restrictSections f' U' τ i.succAbove) (scalarTupleMap_restrict f T U τ i.succAbove)
    (z (τ ∘ i.succAbove))).symm

lemma scalarPullOneForms_exteriorD0 (p : ℕ) (z : Cochains U (functions f) p) :
    scalarPullOneForms f T U p (cochainMap U (exteriorD0 f) p z) =
      cochainMap U' (exteriorD0 f') p (scalarPullFunctions f T U p z) := by
  funext σ
  exact mapOneAcross_d (scalarTupleMap f T U σ) (scalarTupleMap_commutes f T U σ) (z σ)

lemma scalarPullTwoForms_exteriorD1 (p : ℕ) (z : Cochains U (oneForms f) p) :
    scalarPullTwoForms f T U p (cochainMap U (exteriorD1 f) p z) =
      cochainMap U' (exteriorD1 f') p (scalarPullOneForms f T U p z) := by
  funext σ
  exact mapTwoAcross_dOne (scalarTupleMap f T U σ) (scalarTupleMap_commutes f T U σ) (z σ)

end Langlands.AlgebraicGeometry.AffineCechDeRham
