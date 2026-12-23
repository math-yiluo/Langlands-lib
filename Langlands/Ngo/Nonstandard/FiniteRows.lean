import Langlands.Ngo.Support.StalkRows
import Langlands.Geometry.Perverse.GenericRankProof
import Mathlib.LinearAlgebra.DirectSum.Finite

/-! # Finiteness of the total stalk and support rows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 30000] adicDerived

section Interval

variable (F : Type*) [Field F] (D : ℤ → Type*) [∀ i, AddCommGroup (D i)] [∀ i, Module F (D i)]

/-- Include the direct sum over a cohomological interval in the sum over all degrees. -/
def intervalInclusion (a b : ℤ) : (⨁ j : Set.Icc a b, D j) →ₗ[F] ⨁ i, D i :=
  DirectSum.toModule F _ _ fun j => DirectSum.lof F ℤ D j.val

theorem finite_sum_of_interval [∀ i, Module.Finite F (D i)] (a b : ℤ)
    (outside : ∀ i, i ∉ Set.Icc a b → Subsingleton (D i)) :
    Module.Finite F (⨁ i, D i) := by
  classical
  apply Module.Finite.of_surjective (intervalInclusion F D a b)
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | of i x =>
    by_cases h : i ∈ Set.Icc a b
    · let j : Set.Icc a b := ⟨i, h⟩
      refine ⟨DirectSum.lof F _ (fun t : Set.Icc a b => D t) j x, ?_⟩
      rw [intervalInclusion, DirectSum.toModule_lof]
      rfl
    · let : Subsingleton (D i) := outside i h
      exact ⟨0, by rw [map_zero, Subsingleton.elim x 0, map_zero]⟩

end Interval

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- Boundedness restricts the total stalk to finitely many ordinary degrees. -/
theorem finite_stalkTotal (C : Db ℓ X) (x : X) :
    Module.Finite (PadicAlgCl ℓ) (stalkTotal ℓ C x) := by
  obtain ⟨a, ha⟩ := C.property.1.1
  obtain ⟨b, hb⟩ := C.property.1.2
  let D := stalkSpace ℓ C x
  let : ∀ i, Module.Finite (PadicAlgCl ℓ) (D i) := finiteDimensional_stalk ℓ C x
  refine finite_sum_of_interval (PadicAlgCl ℓ) D a b ?_
  intro i hi
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply (fiber ℓ X x).map_isZero
  rw [Set.mem_Icc] at hi
  by_cases h : i < a
  · exact (DerivedCategory.isGE_iff C.obj a).mp ha i h
  · exact (DerivedCategory.isLE_iff C.obj b).mp hb i (by omega)

/-- An ordinary row of any family of perverse retracts is finite dimensional. -/
theorem finite_supportRow {C : Db ℓ X} {P B : ℤ → Heart ℓ X}
    {a : ∀ n : ℤ, (P n).obj⟦-n⟧ ⟶ C} {b : ∀ n : ℤ, C ⟶ (P n).obj⟦-n⟧}
    (sum : PerverseSum ℓ C P a b) (r : ∀ n, Retract (B n) (P n)) (x : X) (m : ℤ) :
    Module.Finite (PadicAlgCl ℓ) (supportRow ℓ B x m) := by
  let D := fun n => stalkSpace ℓ (B n).obj x m
  let : ∀ n, Module.Finite (PadicAlgCl ℓ) (D n) := fun n => finiteDimensional_stalk ℓ (B n).obj x m
  obtain ⟨inv, _, l, u, hb, _⟩ := sum
  refine finite_sum_of_interval (PadicAlgCl ℓ) D l u ?_
  intro n hn
  have hp : 𝟙 (P n).obj = 0 := by
    apply (shiftFunctor (Db ℓ X) (-n)).map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, ← inv n, hb n hn, comp_zero]
  have hz : IsZero (B n).obj := by
    change IsZero ((heart ℓ X).ι.obj (B n))
    rw [IsZero.iff_id_eq_zero, ← ((r n).map (heart ℓ X).ι).retract]
    have hp' : IsZero ((heart ℓ X).ι.obj (P n)) := (IsZero.iff_id_eq_zero _).mpr hp
    rw [hp'.eq_zero_of_tgt (((r n).map (heart ℓ X).ι).i), zero_comp]
  exact ModuleCat.isZero_iff_subsingleton.mp ((stalk ℓ X x m).map_isZero hz)

end Langlands.Ngo.Nonstandard
