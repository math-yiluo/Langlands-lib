import Langlands.Algebra.RankOneMatrixCasimirProjection
import Langlands.Algebra.RankOneMatrixCoinvariantSpectrum
import Langlands.Shimura.Unitary.HarrisRankOneGeneration

/-! # Finite split-invariant subspaces of the positive Witt coinvariants -/

noncomputable section

open UniversalEnvelopingAlgebra
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ Mat
local notation "E" => fun i j : Fin (r + 2) => Matrix.single i j (1 : ℂ)
local notation "hab" => harrisWitt_indices_ne r

variable (π : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "N" => positiveCoinvariantSpan π
local notation "q" => (N).mkQ
local notation "T" => positiveCoinvariantSplit π
local notation "ρU" => lift ℂ π

/-- In the positive Witt coinvariants, span the image of a subspace and the
image of that subspace under one application of the split endomorphism. -/
def harrisWittSplitSubmodule (F : Submodule ℂ V) : Submodule ℂ (V ⧸ N) :=
  F.map q ⊔ (F.map q).map T

instance finiteDimensional_harrisWittSplitSubmodule (F : Submodule ℂ V) [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (harrisWittSplitSubmodule π F) := by
  unfold harrisWittSplitSubmodule
  infer_instance

theorem mem_harrisWittSplitSubmodule_of_mem (F : Submodule ℂ V) {v : V} (hv : v ∈ F) :
    q v ∈ harrisWittSplitSubmodule π F :=
  (le_sup_left : F.map q ≤ harrisWittSplitSubmodule π F) (Submodule.mem_map_of_mem hv)

private theorem swapCoordinates_matrixUnit (i j : Fin (r + 2)) :
    swapCoordinates a b (E i j) = E (Equiv.swap a b i) (Equiv.swap a b j) := by
  ext u v
  simp only [swapCoordinates_apply, Matrix.single_apply, Equiv.swap_apply_eq_iff]

private theorem pair_diagonal_mem_compact : E a a + E b b ∈ compact a b := by
  rw [mem_compact, map_add, swapCoordinates_matrixUnit, swapCoordinates_matrixUnit,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact add_comm (E b b) (E a a)

private theorem middle_single_mem_compact (i j : Middle a b) : E i.val j.val ∈ compact a b := by
  rw [mem_compact, swapCoordinates_matrixUnit,
    Equiv.swap_apply_of_ne_of_ne i.property.1 i.property.2,
    Equiv.swap_apply_of_ne_of_ne j.property.1 j.property.2]

private theorem leviTraceSquare_apply_mem (F : Submodule ℂ V)
    (hF : ∀ X ∈ compact a b, ∀ v ∈ F, π X v ∈ F) {v : V} (hv : v ∈ F) :
    ρU (leviTraceSquare a b) v ∈ F := by
  simp only [leviTraceSquare, map_add, map_smul, map_sum, map_mul, lift_ι_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, pow_two, Module.End.mul_apply]
  refine F.add_mem (F.smul_mem _ ?_) (F.sum_mem fun i _ => F.sum_mem fun j _ =>
      hF _ (middle_single_mem_compact i j) _ (hF _ (middle_single_mem_compact j i) _ hv))
  simpa only [map_add, LinearMap.add_apply] using
    hF _ pair_diagonal_mem_compact _ (hF _ pair_diagonal_mem_compact _ hv)

private theorem positiveTraceSquare_mkQ (v : V) :
    q (ρU (positiveTraceSquare hab) v) = 0 := by
  let e : U →ₗ[ℂ] (V ⧸ N) := (q).comp ((LinearMap.applyₗ (R := ℂ) v).comp (ρU).toLinearMap)
  have hpos (X : positive a b) (u : U) : e (ι ℂ (X : Mat) * u) = 0 := by
    change q (ρU (ι ℂ (X : Mat) * u) v) = 0
    rw [map_mul, Module.End.mul_apply, lift_ι_apply]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_iSup_of_mem X ⟨_, rfl⟩)
  change e (positiveTraceSquare hab) = 0
  simp only [positiveTraceSquare, map_nsmul, map_add, map_sum, hpos, add_zero,
    Finset.sum_const_zero, nsmul_zero]

/-- If the trace Casimir acts by a scalar, a subspace preserved by the compact
Witt Lie algebra yields a split-invariant subspace of the positive coinvariants.
For a finite-dimensional input, this subspace is finite dimensional. -/
theorem mapsTo_positiveCoinvariantSplit_harrisWittSplitSubmodule
    (F : Submodule ℂ V) (hF : ∀ X ∈ compact a b, ∀ v ∈ F, π X v ∈ F)
    (c : ℂ) (hC : ρU (traceSquare (r + 2)) = c • 1) :
    Set.MapsTo T (harrisWittSplitSubmodule π F) (harrisWittSplitSubmodule π F) := by
  let S := harrisWittSplitSubmodule π F
  have hstep (v : V) (hv : v ∈ F) : T (T (q v)) ∈ S := by
    have hCas := rankOneMatrixCasimirProjection hab
    unfold RankOneMatrixCasimirProjectionStatement at hCas
    have he := congrArg (fun u : U => q (ρU u v)) hCas
    have hs :
        c • q v = (1 / 2 : ℂ) • T (T (q v)) -
          (Fintype.card (Middle a b) + 1) • T (q v) + q (ρU (leviTraceSquare a b) v) := by
      simpa only [hC, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        Module.End.one_apply, map_smul, map_add, map_sub,
        map_nsmul, pow_two, map_mul, Module.End.mul_apply, lift_ι_apply,
        positiveCoinvariantSplit_mkQ, positiveTraceSquare_mkQ, add_zero] using he
    have hEq : (1 / 2 : ℂ) • T (T (q v)) =
        c • q v + (Fintype.card (Middle a b) + 1) • T (q v) - q (ρU (leviTraceSquare a b) v) := by
      rw [hs]
      abel
    have hvS : q v ∈ S := mem_harrisWittSplitSubmodule_of_mem π F hv
    have hTv : T (q v) ∈ S :=
      (le_sup_right : (F.map q).map T ≤ S) (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv))
    have hLv : q (ρU (leviTraceSquare a b) v) ∈ S :=
      mem_harrisWittSplitSubmodule_of_mem π F (leviTraceSquare_apply_mem π F hF hv)
    have hhalf : (1 / 2 : ℂ) • T (T (q v)) ∈ S := by
      rw [hEq]
      exact S.sub_mem (S.add_mem (S.smul_mem _ hvS) (S.nsmul_mem hTv _)) hLv
    exact (S.smul_mem_iff (by norm_num : (1 / 2 : ℂ) ≠ 0)).mp hhalf
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨y', hy', rfl⟩ := hy
  obtain ⟨u, hu, rfl⟩ := hy'
  rw [map_add]
  exact S.add_mem ((le_sup_right : (F.map q).map T ≤ S) (Submodule.mem_map_of_mem hx)) (hstep u hu)

end Langlands.Shimura
