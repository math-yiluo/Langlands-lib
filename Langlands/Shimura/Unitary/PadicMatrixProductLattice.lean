import Langlands.Shimura.Unitary.PadicMatrixCharts
import Langlands.Algebra.CentralSimple.MatrixOrderLattice

/-!
# Lattices stable under the integral matrix product order
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open Langlands.Global.AdelicFunctoriality Langlands.CentralSimple.UnitaryMatrixOrder

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "v" => rationalPrimePlace p
local notation "M" => MatrixProduct K v n
local notation "S" => integralMatrixOrder p K n
local notation "Lw" w => adicCompletion K (Subtype.val w)
local notation "Ow" w => adicCompletionIntegers K (Subtype.val w)
local notation "Mw" w => Matrix (Fin n) (Fin n) (Lw w)

/-- A right generator of a lattice over the standard integral matrix product. -/
structure ProductRightGenerator (Λ : Submodule ℤ_[p] M) where
  unit : Mˣ
  mem_iff (X : M) : X ∈ Λ ↔ X * (↑unit⁻¹ : M) ∈ S

private theorem single_mem_order [DecidableEq (FinitePlacesAbove K v)]
    (w : FinitePlacesAbove K v) (A : Mw w) (hA : ∀ i j, A i j ∈ Ow w) :
    Pi.single w A ∈ S :=
  (mem_integralMatrixOrder _).mpr fun q i j => by
    by_cases h : q = w
    · subst q
      rw [Pi.single_eq_same]
      exact hA i j
    · rw [Pi.single_eq_of_ne h]
      exact (Ow q).zero_mem

variable (Λ : Submodule ℤ_[p] (MatrixProduct K (rationalPrimePlace p) n))
  (hstable : ∀ A ∈ integralMatrixOrder p K n, ∀ X ∈ Λ, A * X ∈ Λ)

private def projectedLattice (w : FinitePlacesAbove K v) : Submodule (Ow w) (Mw w) where
  carrier := Λ.map (LinearMap.proj w : M →ₗ[ℤ_[p]] Mw w)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' a _ := by
    classical
    rintro ⟨X, hX, rfl⟩
    let m : Mw w := algebraMap (Ow w) (Mw w) a
    have hm (i j : Fin n) : m i j ∈ Ow w := by
      change (algebraMap (Ow w) (Mw w) a) i j ∈ Ow w
      rw [Matrix.algebraMap_matrix_apply]
      split
      · exact a.property
      · exact (Ow w).zero_mem
    let T : M := Pi.single w m
    refine ⟨T * X, hstable T (single_mem_order w m hm) _ hX, ?_⟩
    change T w * X w = a • X w
    rw [show T w = m from Pi.single_eq_same _ _, Algebra.smul_def]

private theorem projectedLattice_mul_mem (w : FinitePlacesAbove K v) (A : Mw w)
    (hA : ∀ i j, A i j ∈ Ow w) (X : Mw w) (hX : X ∈ projectedLattice Λ hstable w) :
    A * X ∈ projectedLattice Λ hstable w := by
  classical
  obtain ⟨Y, hY, rfl⟩ := hX
  let T : M := Pi.single w A
  refine ⟨T * Y, hstable T (single_mem_order w A hA) _ hY, ?_⟩
  change T w * Y w = A * Y w
  rw [show T w = A from Pi.single_eq_same _ _]

private theorem mem_iff_projected (X : M) :
    X ∈ Λ ↔ ∀ w, X w ∈ projectedLattice Λ hstable w := by
  classical
  constructor
  · intro h w
    exact ⟨X, h, rfl⟩
  · intro h
    change ∀ w, X w ∈ Λ.map (LinearMap.proj w : M →ₗ[ℤ_[p]] Mw w) at h
    choose Y hY hy using h
    have hsingle (w : FinitePlacesAbove K v) : Pi.single w (Y w w) ∈ Λ := by
      rw [show Y w w = (1 : Mw w) * Y w w by rw [one_mul], Pi.single_mul_left]
      exact hstable _ (single_mem_order w 1 (fun i j => by
        rw [Matrix.one_apply]
        split
        · exact (Ow w).one_mem
        · exact (Ow w).zero_mem)) _ (hY w)
    have hsum : (∑ w, Pi.single w (Y w w)) = X := by
      funext q
      rw [Finset.sum_apply, Finset.sum_eq_single q]
      · rw [Pi.single_eq_same]
        exact hy q
      · intro w _ hw
        exact Pi.single_eq_of_ne (Ne.symm hw) _
      · simp
    rw [← hsum]
    exact Submodule.sum_mem _ (fun w _ => hsingle w)

private theorem projectedLattice_isLattice [hΛ : Submodule.IsLattice ℚ_[p] Λ]
    (w : FinitePlacesAbove K v) :
    Submodule.IsLattice (Lw w) (projectedLattice Λ hstable w) := by
  let N := projectedLattice Λ hstable w
  let proj : M →ₗ[ℚ_[p]] Mw w := LinearMap.proj w
  refine ⟨?_, ?_⟩
  · have hfg : (N.restrictScalars ℤ_[p]).FG := hΛ.fg.map (LinearMap.proj w)
    exact Submodule.FG.of_restrictScalars ℤ_[p] hfg
  · have hN : (N : Set (Mw w)) = proj '' (Λ : Set M) := rfl
    have hsp : Submodule.span ℚ_[p] (N : Set (Mw w)) = ⊤ := by
      rw [hN, ← Submodule.map_span, hΛ.span_eq_top, Submodule.map_top,
        LinearMap.range_eq_top.mpr (Function.surjective_eval w)]
    have hle : Submodule.span ℚ_[p] (N : Set (Mw w)) ≤
        (Submodule.span (Lw w) (N : Set (Mw w))).restrictScalars ℚ_[p] :=
      Submodule.span_le.mpr Submodule.subset_span
    rw [hsp] at hle
    exact eq_top_iff.mpr fun x _ => hle (Submodule.mem_top : x ∈ ⊤)

include hstable in
set_option maxHeartbeats 600000 in
/-- A full lattice stable under the matrix product order has a right generator. -/
theorem nonempty_productRightGenerator [Submodule.IsLattice ℚ_[p] Λ] :
    Nonempty (ProductRightGenerator Λ) := by
  let N := projectedLattice Λ hstable
  let P (w : FinitePlacesAbove K v) : RightGenerator (Ow w) (N w) :=
    letI : Submodule.IsLattice (Lw w) (N w) := projectedLattice_isLattice Λ hstable w
    rightGenerator (O := Ow w) (N w) (projectedLattice_mul_mem Λ hstable w)
  let U : Mˣ :=
    ⟨fun w => ((P w).unit : Mw w), fun w => (↑(P w).unit⁻¹ : Mw w),
      funext fun w => (P w).unit.mul_inv, funext fun w => (P w).unit.inv_mul⟩
  refine ⟨⟨U, fun X => (mem_iff_projected Λ hstable X).trans ?_⟩⟩
  exact (forall_congr' fun w => (P w).mem_iff (X w)).trans
    (mem_integralMatrixOrder (X * (↑U⁻¹ : M))).symm

/-- Choose the right generator of a lattice stable under the matrix product order. -/
def productRightGenerator [Submodule.IsLattice ℚ_[p] Λ] : ProductRightGenerator Λ :=
  (nonempty_productRightGenerator Λ hstable).some

variable {Λ}

/-- In the coordinates supplied by a right generator, right multiplication preserves
the lattice exactly for the elements of the standard integral order. -/
theorem ProductRightGenerator.mul_mem_iff (P : ProductRightGenerator Λ) (b : M) :
    (∀ X ∈ Λ, X * b ∈ Λ) ↔ (P.unit : M) * b * (↑P.unit⁻¹ : M) ∈ S := by
  constructor
  · intro h
    have hP : (P.unit : M) ∈ Λ := (P.mem_iff _).mpr (by rw [Units.mul_inv]; exact (S).one_mem)
    exact (P.mem_iff _).mp (h _ hP)
  · intro h X hX
    apply (P.mem_iff _).mpr
    have hprod := (S).mul_mem ((P.mem_iff _).mp hX) h
    simp only [mul_assoc] at hprod ⊢
    rwa [← mul_assoc (↑P.unit⁻¹ : M), Units.inv_mul, one_mul] at hprod

end Langlands.Shimura.KottwitzUnramified.PadicCharts
