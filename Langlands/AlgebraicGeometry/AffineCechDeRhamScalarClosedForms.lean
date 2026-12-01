import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarH1
import Langlands.AlgebraicGeometry.AffineCechDeRhamClosedFormCoordinates
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # A closed frame and its scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

section Algebra

variable {R T A B : Type u} [CommRing R] [CommRing T] [CommRing A] [CommRing B]
  [Algebra R T] [Algebra R A] [Algebra T B] [Algebra A B] [Algebra R B]
  [IsScalarTower R A B] [IsScalarTower R T B] [Algebra.IsPushout R T A B]

private lemma tensorKaehlerEquiv_one_tmul (x : Ω[A⁄R]) :
    KaehlerDifferential.tensorKaehlerEquiv R T A B ((1 : B) ⊗ₜ[A] x) =
      mapOneAcross (algebraMap A B) (fun r => (IsScalarTower.algebraMap_apply R A B r).symm.trans
        (IsScalarTower.algebraMap_apply R T B r)) x := by
  let h (r : R) := (IsScalarTower.algebraMap_apply R A B r).symm.trans (IsScalarTower.algebraMap_apply R T B r)
  let P := KaehlerDifferential.tensorKaehlerEquiv R T A B
  let Q := mapOneAcross (algebraMap A B) h
  change P ((1 : B) ⊗ₜ[A] x) = Q x
  have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => P ((1 : B) ⊗ₜ[A] x) = Q x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨z, rfl⟩
    change P ((1 : B) ⊗ₜ[A] KaehlerDifferential.D R A z) = mapOneAcross (algebraMap A B) h _
    rw [show P = KaehlerDifferential.tensorKaehlerEquiv R T A B from rfl,
      KaehlerDifferential.tensorKaehlerEquiv_tmul_D, mapOneAcross_d, one_smul]
  · simp only [TensorProduct.tmul_zero, map_zero]
  · intro x y _ _ hx hy
    simp only [TensorProduct.tmul_add, map_add, hx, hy]
  · intro a x _ hx
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul B a, map_smul, hx, Q.map_smulₛₗ]

end Algebra

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (T : Type u) [CommRing T] [Algebra R T] (U : Scheme.AffineOpenCover.{u} X)

local notation "f'" => scalarStructure f T
local notation "U'" => scalarAffineCover f T U

variable [IsSeparated f] {κ : Type u} (E : ClosedFormBasis f U κ)

private def scalarTupleBasis {p : ℕ} (τ : Fin (p + 1) → U.I₀) :
    {b : Module.Basis κ (tupleSections f' U' τ) Ω[(tupleSections f' U' τ)⁄T] //
      ∀ k : κ, b k = mapOneAcross (scalarTupleMap f T U τ) (scalarTupleMap_commutes f T U τ) (E.basis τ k)} := by
  let A := tupleSections f U τ
  let B := tupleSections f' U' τ
  let s := scalarTupleMap f T U τ
  let : Algebra A B := s.toAlgebra
  let : Algebra R B := ((algebraMap T B).comp (algebraMap R T)).toAlgebra
  let : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq
    (fun r => (scalarTupleMap_commutes f T U τ r).symm)
  let : Algebra.IsPushout R T A B := CommRingCat.isPushout_iff_isPushout.mp
    (isPushout_scalarSections f T _ _ (inter_scalarAffineCover f T U τ).le
      (isAffineOpen_inter f U τ) (inter_scalarAffineCover f T U τ))
  let F := KaehlerDifferential.tensorKaehlerEquiv R T A B
  refine ⟨((E.basis τ).baseChange B).map F, fun k => ?_⟩
  change F ((E.basis τ).baseChange B k) = _
  rw [Module.Basis.baseChange_apply]
  exact tensorKaehlerEquiv_one_tmul _

/-- The scalar pullbacks of the vectors of a closed frame are again a closed frame. -/
def ClosedFormBasis.scalarExtension : ClosedFormBasis f' U' κ where
  forms k := scalarPullClosedForms f T U (E.forms k)
  basis τ := (scalarTupleBasis f T U E τ).val
  basis_apply {p} τ i k := by
    let θ : Fin 1 → Fin (p + 1) := fun _ => i
    have h := (scalarTupleBasis f T U E τ).property k
    change (scalarTupleBasis f T U E τ).val k = _
    rw [h, E.basis_apply τ i k]
    exact (mapOneAcross_natural _ (scalarTupleMap_commutes f T U (τ ∘ θ)) _
      (scalarTupleMap_commutes f T U τ) (restrictSections f U τ θ) (restrictSections f' U' τ θ)
      (scalarTupleMap_restrict f T U τ θ) ((E.forms k).val (τ ∘ θ))).symm

omit [IsSeparated f] in
/-- Extension by scalars of the canonical map on compatible closed forms. -/
def scalarClosedFormsMap : T ⊗[R] closedForms f U →ₗ[T] closedForms f' U' := by
  let : Module R (closedForms f' U') := Module.restrictScalars R T _
  let : IsScalarTower R T (closedForms f' U') := IsScalarTower.restrictScalars R T _
  let F : closedForms f U →ₗ[R] closedForms f' U' :=
    { (scalarPullClosedForms f T U).toAddMonoidHom with map_smul' := (scalarPullClosedForms f T U).map_smulₛₗ }
  exact F.liftBaseChange T

omit [IsSeparated f] in
@[simp]
lemma scalarClosedFormsMap_tmul (t : T) (z : closedForms f U) :
    scalarClosedFormsMap f T U (t ⊗ₜ[R] z) = t • scalarPullClosedForms f T U z := rfl

variable [Fintype κ] [IsIso f.appTop] [IsIso (scalarStructure f T).appTop]

/-- With constant global functions on each scheme, the closed form
modules are identified by the basis and its actual scalar pullback. -/
def closedFormsScalarEquiv : T ⊗[R] closedForms f U ≃ₗ[T] closedForms f' U' :=
  (E.baseRingBasis.baseChange T).equiv (E.scalarExtension f T U).baseRingBasis (Equiv.refl κ)

lemma closedFormsScalarEquiv_toLinearMap :
    (closedFormsScalarEquiv f T U E).toLinearMap = scalarClosedFormsMap f T U := by
  apply (E.baseRingBasis.baseChange T).ext
  intro k
  rw [LinearEquiv.coe_coe, closedFormsScalarEquiv, Module.Basis.equiv_apply, Equiv.refl_apply,
    Module.Basis.baseChange_apply, scalarClosedFormsMap_tmul, one_smul,
    ClosedFormBasis.baseRingBasis_apply, ClosedFormBasis.baseRingBasis_apply]
  rfl

end Langlands.AlgebraicGeometry.AffineCechDeRham
