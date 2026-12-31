import Langlands.GroupScheme.KottwitzKillingDecompositionStatement
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Periods of transferred trace forms -/

noncomputable section
universe u
namespace Langlands.GroupScheme.KottwitzHilbert
open Module

/-- Directions all of whose scalar multiples are additive periods. -/
def periods {F V : Type u} [Field F] [AddCommGroup V] [Module F V] (f : V → F) : Submodule F V where
  carrier := {x | ∀ (y : V) (c : F), f (y + c • x) = f y}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z c
    rw [smul_add, ← add_assoc, hy, hx]
  smul_mem' := by
    intro c x hx y t
    rw [smul_smul, hx]

section Trace

variable {K A : Type u} [Field K] [Ring A] [Algebra K A] [IsSimpleRing A]
  (T : A →ₗ[K] K) (hT : T 1 ≠ 0) (ht : ∀ a b, T (a * b) = T (b * a))

include hT ht

private lemma trace_separates (x : A) (hx : ∀ y, T (x * y) = 0) : x = 0 := by
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' {a | ∀ b, T (a * b) = 0}
    (by intro b; simp)
    (by intro a b ha hb c; simp [add_mul, map_add, ha c, hb c])
    (by intro a ha b; simp [neg_mul, map_neg, ha b])
    (by intro a b hb c; rw [mul_assoc, ht, mul_assoc]; exact hb _)
    (by intro a b ha c; rw [mul_assoc]; exact ha _)
  have mem (a : A) : a ∈ I ↔ ∀ b, T (a * b) = 0 := by simp [I]
  have hm : x ∈ I := (mem x).mpr hx
  rcases eq_bot_or_eq_top I with h | h
  · rwa [h, TwoSidedIdeal.mem_bot] at hm
  · have h1 : (1 : A) ∈ I := by rw [h]; trivial
    exfalso
    apply hT
    have e : ∀ b, T (1 * b) = 0 := (mem 1).mp h1
    simpa using e 1

/-- The trace of the square on the trace kernel has no nonzero period, even
when read through a surjective additive functional to a smaller field. -/
theorem periods_trace_sq {F : Type u} [Field F] [CharZero K]
    [Module F (LinearMap.ker T)] (l : K →+ F) (hl : Function.Surjective l)
    (x : LinearMap.ker T) (hx : x ∈ periods (fun y : LinearMap.ker T => l (T (y.val ^ 2)))) :
    x = 0 := by
  have h (y : LinearMap.ker T) : l (T ((y.val + x.val) ^ 2)) = l (T (y.val ^ 2)) := by
    simpa using hx y 1
  have hz : l (T (x.val ^ 2)) = 0 := by simpa using h 0
  have hp (y : LinearMap.ker T) : l (2 * T (x.val * y.val)) = 0 := by
    have hh := h y
    rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, map_add, map_add, map_add, ht y.val x.val,
      map_add, map_add, map_add, hz] at hh
    rw [two_mul, map_add]
    exact add_left_cancel (a := l (T (y.val ^ 2))) (by simpa [add_assoc] using hh)
  have hk (y : LinearMap.ker T) : T (x.val * y.val) = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ := hl 1
    have h' := hp ((b / (2 * T (x.val * y.val))) • y)
    rw [Submodule.coe_smul_of_tower, mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm,
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hne), hb] at h'
    exact one_ne_zero h'
  apply Subtype.ext
  apply trace_separates T hT ht
  intro y
  let a := T y / T 1
  have hy : y - a • (1 : A) ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hT, sub_self]
  have e := hk ⟨_, hy⟩
  have ex : T x.val = 0 := x.property
  change T (x.val * (y - a • 1)) = 0 at e
  simpa only [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, ex, smul_zero, sub_zero] using e

end Trace

open scoped TensorProduct

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
private theorem kernel_dim {A : Type u} [Ring A] [Algebra K A] [FiniteDimensional K A]
    (T : A →ₗ[K] K) (hT : T 1 ≠ 0) : 1 + finrank K (LinearMap.ker T) = finrank K A := by
  have hs : Function.Surjective T := LinearMap.surjective_iff_ne_zero.mpr fun h => hT (by rw [h]; rfl)
  have h := T.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at h

/-- The two trace-zero parts have equal dimensions and both transferred square
traces have trivial periods. -/
theorem division_periods {D V : Type u} [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] [Algebra.IsCentral K D] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hd : finrank K V = CentralSimple.reducedDegree K D)
    {F : Type u} [Field F] [Module F (LinearMap.ker (LinearMap.trace K V))]
    [Module F (LinearMap.ker (CentralSimple.reducedTraceLinear K D))]
    (l : K →+ F) (hl : Function.Surjective l) :
    let T := LinearMap.trace K V
    let S := CentralSimple.reducedTraceLinear K D
    finrank K (LinearMap.ker T) = finrank K (LinearMap.ker S) ∧
      (∀ x ∈ periods (fun y : LinearMap.ker T => l (T (y.val ^ 2))), x = 0) ∧
      (∀ x ∈ periods (fun y : LinearMap.ker S => l (S (y.val ^ 2))), x = 0) := by
  classical
  let T := LinearMap.trace K V
  let S := CentralSimple.reducedTraceLinear K D
  have hd0 := (CentralSimple.reducedDegree_pos K D).ne'
  have hn : finrank K V ≠ 0 := by rw [hd]; exact hd0
  have : Nonempty (Fin (finrank K V)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have : IsSimpleRing (Module.End K V) := IsSimpleRing.of_ringEquiv
    (LinearMap.toMatrixAlgEquiv (finBasis K V)).symm.toRingEquiv inferInstance
  have hT : T 1 ≠ 0 := by
    rw [LinearMap.trace_one]
    exact Nat.cast_ne_zero.mpr hn
  let e := CentralSimple.finiteGaloisSplittingChart K D
  let L := CentralSimple.finiteGaloisSplittingField K D
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hS : S 1 ≠ 0 := by
    intro h
    have g := CentralSimple.algebraMap_reducedTraceLinear K D e 1
    change algebraMap K L (S 1) = _ at g
    rw [h, map_zero, ← Algebra.TensorProduct.one_def, map_one, Matrix.trace_one,
      Fintype.card_fin] at g
    exact Nat.cast_ne_zero.mpr hd0 g.symm
  have hcyc (a b : D) : S (a * b) = S (b * a) := by
    apply (algebraMap K L).injective
    unfold S
    rw [CentralSimple.algebraMap_reducedTraceLinear K D e,
      CentralSimple.algebraMap_reducedTraceLinear K D e, ← one_mul (1 : L),
      ← Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.tmul_mul_tmul,
      map_mul, map_mul, Matrix.trace_mul_comm]
  refine ⟨Nat.add_left_cancel (n := 1) ?_, periods_trace_sq T hT (LinearMap.trace_mul_comm K) l hl,
    periods_trace_sq S hS hcyc l hl⟩
  rw [kernel_dim T hT, kernel_dim S hS, Module.finrank_linearMap, hd,
    CentralSimple.finrank_eq_reducedDegree_mul_self]

end Langlands.GroupScheme.KottwitzHilbert
