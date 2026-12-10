import Langlands.Algebra.ReductiveCenterProjection
import Langlands.Algebra.KillingCasimir
import Langlands.Algebra.KillingCenterQuotient
import Mathlib.Algebra.Lie.Prod

/-!
# The center and derived ideal of a reductive Lie algebra

When the central quotient has nondegenerate Killing form, its Casimir
in the adjoint action on the original algebra projects onto the derived
ideal. This gives the center–derived decomposition for a central radical.
-/

noncomputable section

open Function LieAlgebra Module

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

attribute [local instance] LieRing.ofAssociativeRing

local notation "Z" => LieAlgebra.center K L
local notation "S" => L ⧸ Z
local notation "D" => LieAlgebra.derivedSeries K L 1
local notation "π" => centerQuotientLieHom (K := K) (L := L)

/-- The central quotient acts on the original Lie algebra by the
adjoint action of any lift. -/
def centerQuotientAdjointAction : S →ₗ⁅K⁆ End K L :=
  let f := (Z).toSubmodule.liftQ (LieAlgebra.ad K L).toLinearMap (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    change ⁅x, y⁆ = 0
    rw [← lie_skew, show ⁅y, x⁆ = 0 from hx y, neg_zero])
  { toLinearMap := f
    map_lie' := by
      intro x y
      obtain ⟨x, rfl⟩ := centerQuotientLieHom_surjective x
      obtain ⟨y, rfl⟩ := centerQuotientLieHom_surjective y
      rw [← (π).map_lie]
      exact (LieAlgebra.ad K L).map_lie x y }

local notation "ρ" => centerQuotientAdjointAction (K := K) (L := L)

@[simp]
theorem centerQuotientAdjointAction_apply_mk (x : L) :
    ρ (π x) = LieAlgebra.ad K L x := rfl

private theorem centerQuotientLieHom_adjointAction (y : S) (x : L) :
    π (ρ y x) = LieAlgebra.ad K S y (π x) := by
  obtain ⟨z, rfl⟩ := centerQuotientLieHom_surjective y
  simp only [centerQuotientAdjointAction_apply_mk, LieAlgebra.ad_apply, LieHom.map_lie]

variable [FiniteDimensional K L] [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)]

/-- The Casimir for the central quotient acting on the original
algebra. It is the projection onto the derived ideal. -/
def casimirDerivedProjection : End K L :=
  killingCasimirAction ρ (Module.finBasis K S)

local notation "C" => casimirDerivedProjection (K := K) (L := L)

@[simp]
theorem centerQuotientLieHom_casimirDerivedProjection (x : L) : π (C x) = π x := by
  have h := LinearMap.congr_fun (killingCasimirAction_ad (Module.finBasis K S)) (π x)
  simp only [killingCasimirAction, LinearMap.sum_apply, Module.End.mul_apply,
    Module.End.one_apply] at h
  simpa only [casimirDerivedProjection, killingCasimirAction, LinearMap.sum_apply,
    Module.End.mul_apply, map_sum, centerQuotientLieHom_adjointAction] using h

theorem casimirDerivedProjection_mem_derived (x : L) : C x ∈ D := by
  have hρ (y : S) (z : L) : ρ y z ∈ (D : LieSubalgebra K L).toSubmodule := by
    obtain ⟨y, rfl⟩ := centerQuotientLieHom_surjective y
    rw [centerQuotientAdjointAction_apply_mk, LieAlgebra.ad_apply, coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨y, z, rfl⟩
  simp only [casimirDerivedProjection, killingCasimirAction, LinearMap.sum_apply,
    Module.End.mul_apply]
  exact (D).toSubmodule.sum_mem fun _ _ => hρ _ _

theorem casimirDerivedProjection_eq_zero_of_mem_center {x : L} (hx : x ∈ Z) :
    C x = 0 := by
  have hρ (y : S) : ρ y x = 0 := by
    obtain ⟨y, rfl⟩ := centerQuotientLieHom_surjective y
    rw [centerQuotientAdjointAction_apply_mk, LieAlgebra.ad_apply]
    exact hx y
  simp only [casimirDerivedProjection, killingCasimirAction, LinearMap.sum_apply,
    Module.End.mul_apply, hρ, map_zero, Finset.sum_const_zero]

private theorem casimirDerivedProjection_lie (x y : L) : C ⁅x, y⁆ = ⁅x, y⁆ := by
  have h := (commute_killingCasimirAction ρ (Module.finBasis K S) (π x)).symm
  have hy : C ⁅x, y⁆ = ⁅x, C y⁆ := by
    simpa only [casimirDerivedProjection, centerQuotientAdjointAction_apply_mk,
      Module.End.mul_apply, LieAlgebra.ad_apply] using LinearMap.congr_fun h.eq y
  have hz : C y - y ∈ Z :=
    (centerQuotientLieHom_eq_zero_iff _).mp (by rw [map_sub,
      centerQuotientLieHom_casimirDerivedProjection, sub_self])
  have hxy : ⁅x, C y - y⁆ = 0 := hz x
  rw [lie_sub, sub_eq_zero] at hxy
  exact hy.trans hxy

theorem casimirDerivedProjection_eq_self_of_mem_derived {x : L} (hx : x ∈ D) :
    C x = x := by
  have hD : (D : LieSubalgebra K L).toSubmodule ≤ LinearMap.ker (C - 1) := by
    rw [coe_derivedSeries_one_eq, Submodule.span_le]
    rintro z ⟨u, v, rfl⟩
    change (C - 1) ⁅u, v⁆ = 0
    rw [LinearMap.sub_apply, Module.End.one_apply, casimirDerivedProjection_lie, sub_self]
  exact sub_eq_zero.mp (hD hx)

theorem isCompl_center_derived_of_isKilling_centerQuotient :
    IsCompl (Z).toSubmodule (D).toSubmodule := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxZ hxD
    exact (casimirDerivedProjection_eq_self_of_mem_derived (K := K) hxD).symm.trans
      (casimirDerivedProjection_eq_zero_of_mem_center (K := K) hxZ)
  · rw [codisjoint_iff]
    apply top_unique
    intro x _
    have hZ : x - C x ∈ Z :=
      (centerQuotientLieHom_eq_zero_iff _).mp (by rw [map_sub,
        centerQuotientLieHom_casimirDerivedProjection, sub_self])
    exact Submodule.mem_sup.mpr ⟨x - C x, hZ, C x, casimirDerivedProjection_mem_derived x,
      sub_add_cancel _ _⟩

/-- Addition identifies the product of the center and the derived ideal
with the original Lie algebra. -/
def centerProdDerivedEquiv : (Z × D) ≃ₗ⁅K⁆ L :=
  { (Z).toSubmodule.prodEquivOfIsCompl (D).toSubmodule
      isCompl_center_derived_of_isKilling_centerQuotient with
    map_lie' := by
      rintro ⟨z, x⟩ ⟨w, y⟩
      change ⁅(z : L), (w : L)⁆ + ⁅(x : L), (y : L)⁆ =
        ⁅(z : L) + (x : L), (w : L) + (y : L)⁆
      have hzw : ⁅(z : L), (w : L)⁆ = 0 := w.2 z
      have hxw : ⁅(x : L), (w : L)⁆ = 0 := w.2 x
      have hzy : ⁅(z : L), (y : L)⁆ = 0 := by
        rw [← lie_skew, show ⁅(y : L), (z : L)⁆ = 0 from z.2 y, neg_zero]
      simp only [add_lie, lie_add, hzw, hxw, hzy, zero_add] }

@[simp]
theorem centerProdDerivedEquiv_apply (z : Z) (x : D) :
    centerProdDerivedEquiv (z, x) = (z : L) + (x : L) := rfl

/-- The derived ideal maps isomorphically to the central quotient. -/
def derivedCenterQuotientEquiv : D ≃ₗ⁅K⁆ S := by
  apply LieEquiv.ofBijective ((π).comp (D).incl)
  constructor
  · intro x y hxy
    apply Subtype.ext
    have hZ : (x : L) - y ∈ Z :=
      (centerQuotientLieHom_eq_zero_iff _).mp (by rw [map_sub]; exact sub_eq_zero.mpr hxy)
    have hD : (x : L) - y ∈ D := (D).toSubmodule.sub_mem x.2 y.2
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp
      (isCompl_center_derived_of_isKilling_centerQuotient (K := K) (L := L)).disjoint) _ hZ hD)
  · intro y
    obtain ⟨x, rfl⟩ := centerQuotientLieHom_surjective y
    exact ⟨⟨C x, casimirDerivedProjection_mem_derived x⟩,
      centerQuotientLieHom_casimirDerivedProjection x⟩

omit [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)] in
theorem isCompl_center_derived_of_radical_eq_center [CharZero K]
    (h : LieAlgebra.radical K L = Z) : IsCompl (Z).toSubmodule (D).toSubmodule :=
  by
    letI : HasCentralRadical K L := ⟨h⟩
    exact isCompl_center_derived

omit [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)] in
theorem isKilling_derived_of_radical_eq_center [CharZero K]
    (h : LieAlgebra.radical K L = Z) : LieAlgebra.IsKilling K D := by
  let : LieAlgebra.IsKilling K S := isKilling_centerQuotient h
  exact (derivedCenterQuotientEquiv (K := K) (L := L)).symm.isKilling

end Langlands.Algebra
