import Langlands.AlgebraicGeometry.AffineDeRhamExteriorDifferential
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarH1
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Scalar extension on differential-form cochains -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open KaehlerDifferential
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 768
set_option maxHeartbeats 500000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms Langlands.Algebra
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (T : Type u) [CommRing T] [Algebra R T] (U : Scheme.AffineOpenCover.{u} X)
  [IsSeparated f]

local notation "f'" => scalarStructure f T
local notation "U'" => scalarAffineCover f T U

section Tuple

variable {p : ℕ} (σ : Fin (p + 1) → U.I₀)

local notation "A" => tupleSections f U σ
local notation "B" => tupleSections f' U' σ
local notation "ρ" => scalarTupleMap f T U σ

private abbrev algebraRTuple : Algebra R B :=
  ((algebraMap T B).comp (algebraMap R T)).toAlgebra

private abbrev algebraTuple : Algebra A B := (ρ).toAlgebra

private lemma tuplePushout :
    letI := algebraRTuple f T U σ
    letI := algebraTuple f T U σ
    letI : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower R A B :=
      IsScalarTower.of_algebraMap_eq (fun r => (scalarTupleMap_commutes f T U σ r).symm)
    Algebra.IsPushout R A T B := by
  let := algebraRTuple f T U σ
  let := algebraTuple f T U σ
  let : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (scalarTupleMap_commutes f T U σ r).symm)
  exact (CommRingCat.isPushout_iff_isPushout.mp
    (isPushout_scalarSections f T _ _ (inter_scalarAffineCover f T U σ).le
      (isAffineOpen_inter f U σ) (inter_scalarAffineCover f T U σ))).symm

/-- Scalar extension of the degree-`n` forms on a tuple intersection. -/
def scalarTupleExteriorEquiv (n : ℕ) :
    T ⊗[R] ExteriorForms R A n ≃ₗ[T] ExteriorForms T B n := by
  let := algebraRTuple f T U σ
  let := algebraTuple f T U σ
  let : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (scalarTupleMap_commutes f T U σ r).symm)
  let := tuplePushout f T U σ
  exact baseChangeExteriorFormsEquiv R A T B n

/-- The tuple equivalence pulls back the functions and coefficient of a
differential monomial to the actual scalar-extended intersection. -/
lemma scalarTupleExteriorEquiv_tmul_monomial (n : ℕ) (t : T) (a : A) (v : Fin n → A) :
    scalarTupleExteriorEquiv f T U σ n (t ⊗ₜ[R] (a • differentialMonomial R A n v)) =
      t • (ρ a • differentialMonomial T B n (ρ ∘ v)) := by
  let := algebraRTuple f T U σ
  let := algebraTuple f T U σ
  let : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (scalarTupleMap_commutes f T U σ r).symm)
  let := tuplePushout f T U σ
  exact baseChangeExteriorFormsEquiv_tmul R A T B n t a v

private def scalarTupleOneEquiv : T ⊗[R] Ω[A⁄R] ≃ₗ[T] Ω[B⁄T] := by
  let := algebraRTuple f T U σ
  let := algebraTuple f T U σ
  let : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (scalarTupleMap_commutes f T U σ r).symm)
  let : Algebra.IsPushout R T A B := (tuplePushout f T U σ).symm
  exact tensorKaehlerEquivBase R T A B

private lemma scalarTupleOneEquiv_tmul (t : T) (x : Ω[A⁄R]) :
    scalarTupleOneEquiv f T U σ (t ⊗ₜ[R] x) =
      t • mapOneAcross ρ (scalarTupleMap_commutes f T U σ) x := by
  let := algebraRTuple f T U σ
  let := algebraTuple f T U σ
  let : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (scalarTupleMap_commutes f T U σ r).symm)
  let : Algebra.IsPushout R T A B := (tuplePushout f T U σ).symm
  exact tensorKaehlerEquivBase_tmul R T A B t x

private lemma scalarTupleTwoEquiv_tmul (t : T) (x : Two R A) :
    scalarTupleExteriorEquiv f T U σ 2 (t ⊗ₜ[R] x) =
      t • mapTwoAcross ρ (scalarTupleMap_commutes f T U σ) x := by
  let : Module R (Two T B) := Module.restrictScalars R T _
  let : IsScalarTower R T (Two T B) := IsScalarTower.restrictScalars R T _
  let v := mapTwoAcross ρ (scalarTupleMap_commutes f T U σ)
  let E := scalarTupleExteriorEquiv f T U σ 2
  let F : Two R A →ₗ[R] Two T B := E.toLinearMap.restrictScalars R ∘ₗ TensorProduct.mk R T (Two R A) 1
  let G : Two R A →ₗ[R] Two T B :=
    { toFun := v
      map_add' := v.map_add
      map_smul' := fun r x => by
        change v (r • x) = (algebraMap R T r) • v x
        rw [← IsScalarTower.algebraMap_smul A r, v.map_smulₛₗ, scalarTupleMap_commutes,
          IsScalarTower.algebraMap_smul] }
  have h : F = G := by
    apply LinearMap.ext_on_range (scaledDifferentialMonomial_span R A 2)
    rintro ⟨a, u⟩
    change scalarTupleExteriorEquiv f T U σ 2 ((1 : T) ⊗ₜ[R] (a • differentialMonomial R A 2 u)) =
      v (a • differentialMonomial R A 2 u)
    rw [scalarTupleExteriorEquiv_tmul_monomial, one_smul, v.map_smulₛₗ]
    apply congrArg (fun ω : Two T B => ρ a • ω)
    change exteriorPower.ιMulti B 2 (D T B ∘ (ρ ∘ u)) =
      mapTwoAcross ρ (scalarTupleMap_commutes f T U σ) (exteriorPower.ιMulti A 2 (D R A ∘ u))
    rw [mapTwoAcross_ιMulti]
    apply congrArg (exteriorPower.ιMulti B 2)
    funext i
    exact (mapOneAcross_d ρ (scalarTupleMap_commutes f T U σ) (u i)).symm
  have ht : t ⊗ₜ[R] x = t • ((1 : T) ⊗ₜ[R] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul]
  have hx : E ((1 : T) ⊗ₜ[R] x) = v x := LinearMap.congr_fun h x
  exact congrArg (t • ·) hx

end Tuple

variable [Finite U.I₀]

/-- Scalar extension of all one-form cochains, using the finite product
of the comparisons on tuple intersections. -/
def scalarOneFormCochainEquiv (p : ℕ) : T ⊗[R] Cochains U (oneForms f) p ≃ₗ[T]
    Cochains U' (oneForms f') p := by
  classical
  letI := Fintype.ofFinite U.I₀
  exact (TensorProduct.piRight R T T
    (fun σ : Fin (p + 1) → U.I₀ => (oneForms f).obj (op (inter (coverOpens U) σ)))).trans
    (LinearEquiv.piCongrRight fun σ => scalarTupleOneEquiv f T U σ)

@[simp]
lemma scalarOneFormCochainEquiv_tmul (p : ℕ) (t : T) (x : Cochains U (oneForms f) p) :
    scalarOneFormCochainEquiv f T U p (t ⊗ₜ[R] x) = t • scalarPullOneForms f T U p x := by
  funext σ
  exact scalarTupleOneEquiv_tmul f T U σ t (x σ)

/-- Scalar extension of all two-form cochains on the actual affine cover. -/
def scalarTwoFormCochainEquiv (p : ℕ) : T ⊗[R] Cochains U (twoForms f) p ≃ₗ[T]
    Cochains U' (twoForms f') p := by
  classical
  letI := Fintype.ofFinite U.I₀
  exact (TensorProduct.piRight R T T
    (fun σ : Fin (p + 1) → U.I₀ => (twoForms f).obj (op (inter (coverOpens U) σ)))).trans
    (LinearEquiv.piCongrRight fun σ => scalarTupleExteriorEquiv f T U σ 2)

@[simp]
lemma scalarTwoFormCochainEquiv_tmul (p : ℕ) (t : T) (x : Cochains U (twoForms f) p) :
    scalarTwoFormCochainEquiv f T U p (t ⊗ₜ[R] x) = t • scalarPullTwoForms f T U p x := by
  funext σ
  exact scalarTupleTwoEquiv_tmul f T U σ t (x σ)

/-- Base change of the full degree-one term of the Čech–de Rham total complex. -/
def scalarTotalOneEquiv : T ⊗[R] C1 f U ≃ₗ[T] C1 f' U' :=
  (TensorProduct.prodRight R T T _ _).trans
    (LinearEquiv.prodCongr (scalarFunctionCochainEquiv f T U 1)
      (scalarOneFormCochainEquiv f T U 0))

/-- Base change of the full degree-two term of the Čech–de Rham total complex. -/
def scalarTotalTwoEquiv : T ⊗[R] C2 f U ≃ₗ[T] C2 f' U' :=
  (TensorProduct.prodRight R T T _ _).trans
    (LinearEquiv.prodCongr (scalarFunctionCochainEquiv f T U 2)
      ((TensorProduct.prodRight R T T _ _).trans
        (LinearEquiv.prodCongr (scalarOneFormCochainEquiv f T U 1)
          (scalarTwoFormCochainEquiv f T U 0))))

@[simp]
lemma scalarTotalOneEquiv_tmul (t : T) (z : C1 f U) :
    scalarTotalOneEquiv f T U (t ⊗ₜ[R] z) = t • scalarTotalOne f T U z := by
  change (scalarFunctionCochainEquiv f T U 1 (t ⊗ₜ[R] z.1),
    scalarOneFormCochainEquiv f T U 0 (t ⊗ₜ[R] z.2)) = _
  rw [scalarFunctionCochainEquiv_tmul, scalarOneFormCochainEquiv_tmul]
  rfl

@[simp]
lemma scalarTotalTwoEquiv_tmul (t : T) (z : C2 f U) :
    scalarTotalTwoEquiv f T U (t ⊗ₜ[R] z) = t • scalarTotalTwo f T U z := by
  change (scalarFunctionCochainEquiv f T U 2 (t ⊗ₜ[R] z.1),
    scalarOneFormCochainEquiv f T U 1 (t ⊗ₜ[R] z.2.1),
    scalarTwoFormCochainEquiv f T U 0 (t ⊗ₜ[R] z.2.2)) = _
  rw [scalarFunctionCochainEquiv_tmul, scalarOneFormCochainEquiv_tmul, scalarTwoFormCochainEquiv_tmul]
  rfl

/-- The scalar equivalences intertwine the first total differential. -/
lemma scalarTotalOneEquiv_D0 (z : T ⊗[R] C0 f U) :
    scalarTotalOneEquiv f T U ((D0 f U).baseChange T z) =
      D0 f' U' (scalarFunctionCochainEquiv f T U 0 z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    simp only [LinearMap.baseChange_tmul, scalarTotalOneEquiv_tmul,
      scalarFunctionCochainEquiv_tmul, map_smul, scalarTotalOne_D0]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The scalar equivalences intertwine the second total differential. -/
lemma scalarTotalTwoEquiv_D1 (z : T ⊗[R] C1 f U) :
    scalarTotalTwoEquiv f T U ((D1 f U).baseChange T z) =
      D1 f' U' (scalarTotalOneEquiv f T U z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    simp only [LinearMap.baseChange_tmul, scalarTotalTwoEquiv_tmul,
      scalarTotalOneEquiv_tmul, map_smul, scalarTotalTwo_D1]
  | add x y hx hy => simp only [map_add, hx, hy]

end Langlands.AlgebraicGeometry.AffineCechDeRham
