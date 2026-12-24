import Langlands.Endoscopy.Weighted.DiagonalProjector

/-! # Rational root powers separating a deck orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (s : Bool)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k K)

/-- Trace a power of the identity root coordinate after multiplying by a basis scalar. -/
def traceRoot (i : ι) (j : ℕ) : P.rationalPatch s :=
  (P.descent s).trace (algebraMap K _ (b i) * (P.chart s).z n 1 ^ j)

omit [Fintype ι] in
theorem traceRoot_piece (r : Bool) (i : ι) (j : ℕ) :
    P.Piece s r j (P.traceRoot s b i j).val (P.traceRoot r b i j).val := by
  simpa only [one_mul, traceRoot] using
    ((((Piece.root (P := P) (s := s) (r := r) 1).pow j).constant_mul (b i)).trace)

open scoped Classical

private theorem trace_decompose (x : P.Patch s) :
    ∑ i, algebraMap K _ (b.traceDual i) *
      ((P.descent s).trace (algebraMap K _ (b i) * x)).val = x := by
  induction x using (P.descent s).induction_on with
  | add y z hy hz =>
    simp only [mul_add, map_add, Subalgebra.coe_add, Finset.sum_add_distrib, hy, hz]
  | tmul c a =>
    have he : ∑ i, algebraMap k K (Algebra.trace k K (b i * c)) * b.traceDual i = c := by
      simpa only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.smul_def,
        mul_comm c] using b.traceDual.sum_repr c
    conv_rhs => rw [← he, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, (P.descent s).trace_algebraMap_mul, map_mul (algebraMap K (P.Patch s)),
      Subalgebra.coe_smul, Algebra.smul_def _ a.val, ← IsScalarTower.algebraMap_apply]
    ring

/-- All conjugates of a power are recovered from the same rational functions. -/
theorem traceRoot_sum (σ : Gal(K/k)) (j : ℕ) :
    ∑ i, algebraMap K _ (σ (b.traceDual i)) * (P.traceRoot s b i j).val =
      (P.chart s).z n σ ^ j := by
  have he := congrArg (P.transport s σ) (P.trace_decompose s b ((P.chart s).z n 1 ^ j))
  rw [map_sum, map_pow, transport_z, mul_one] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [map_mul, transport_base]
  exact congrArg (_ * ·) ((P.traceRoot s b i j).property σ).symm

variable [NeZero n] {Ω : Type*} [Field Ω] [Algebra K Ω] (f : P.Patch s →ₐ[K] Ω)

/-- At least one root coordinate remains nonzero, even at a branch point. -/
theorem exists_root_ne (hd : 1 < Module.finrank k K) : ∃ σ, f ((P.chart s).z n σ) ≠ 0 := by
  have : Nontrivial Gal(K/k) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [IsGalois.card_aut_eq_finrank]; exact hd)
  obtain ⟨σ, τ, hστ⟩ := exists_pair_ne Gal(K/k)
  by_contra! hz
  have hr (i) : f ((P.chart s).rhs n ((P.chart s).t n) i) = 0 := by
    rw [← DiagonalChart.z_pow, map_pow, hz, zero_pow (NeZero.ne n)]
  obtain ⟨x, y, he⟩ := (P.chart s).coprime n ((P.chart s).t n) hστ
  have e := congrArg f he
  rw [map_add, map_mul, map_mul, hr, hr, mul_zero, mul_zero, zero_add, map_one] at e
  exact zero_ne_one e

variable [Fintype (rootsOfUnity n K)]

include P in
private theorem isolate_one (c : rootsOfUnity n K → Ω) (u : rootsOfUnity n K → Ω)
    (hu : ∀ ξ, u ξ ^ n = 1) (h1 : ∀ ξ, u ξ = 1 ↔ ξ = 1)
    (he : ∀ j : Fin n, ∑ ξ, c ξ * u ξ ^ j.val = 0) : c 1 = 0 := by
  classical
  have ht : ∑ j ∈ Finset.range n, ∑ ξ, c ξ * u ξ ^ j = 0 :=
    Finset.sum_eq_zero fun j hj => he ⟨j, Finset.mem_range.mp hj⟩
  rw [Finset.sum_comm, Finset.sum_eq_single (1 : rootsOfUnity n K)] at ht
  · have hn : (n : Ω) ≠ 0 := by
      simpa using (map_ne_zero_iff (algebraMap K Ω) (algebraMap K Ω).injective).mpr
        P.primitive.neZero'.out
    rw [← Finset.mul_sum] at ht
    simp only [(h1 1).mpr rfl, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at ht
    exact (mul_eq_zero.mp ht).resolve_right hn
  · intro ξ _ hξ
    have hz := (mul_eq_zero.mp ((geom_sum_mul (u ξ) n).trans (sub_eq_zero.mpr (hu ξ)))).resolve_right
      (sub_ne_zero.mpr (mt (h1 ξ).mp hξ))
    rw [← Finset.mul_sum, hz, mul_zero]
  · simp

/-- Any weighted sum on the deck orbit annihilating these rational functions
has zero coefficient at the identity. -/
theorem traceRoot_separates (hd : 1 < Module.finrank k K) (c : rootsOfUnity n K → Ω)
    (h : ∀ (i : ι) (j : Fin n), ∑ ξ, c ξ * f (P.scale s ξ⁻¹ (P.traceRoot s b i j.val).val) = 0) :
    c 1 = 0 := by
  obtain ⟨σ, hσ⟩ := P.exists_root_ne s f hd
  let u (ξ : rootsOfUnity n K) := algebraMap K Ω (σ (ξ⁻¹).val.val)
  refine P.isolate_one c u ?_ ?_ ?_
  · intro ξ
    unfold u
    rw [← map_pow, ← map_pow, (mem_rootsOfUnity' n _).mp (ξ⁻¹).property, map_one, map_one]
  · intro ξ
    constructor
    · intro he
      have hh : u ξ = u 1 := by rw [he]; simp [u]
      have : ξ⁻¹ = (1 : rootsOfUnity n K)⁻¹ :=
        rootsOfUnity.coe_injective (σ.injective ((algebraMap K Ω).injective hh))
      exact inv_injective this
    · rintro rfl
      simp [u]
  · intro j
    have ht : ∑ ξ, c ξ * f (P.scale s ξ⁻¹ ((P.chart s).z n σ ^ j.val)) = 0 := by
      rw [← P.traceRoot_sum s b σ]
      simp only [map_sum, map_mul, AlgHom.commutes, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp_rw [mul_left_comm (c _) (algebraMap K Ω _)]
      rw [← Finset.mul_sum, h i j, mul_zero]
    apply (mul_eq_zero.mp (show (∑ ξ, c ξ * u ξ ^ j.val) * f ((P.chart s).z n σ) ^ j.val = 0
      from ?_)).resolve_right (pow_ne_zero _ hσ)
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun ξ _ => ?_) ht
    rw [map_pow, scale_z, map_pow, map_mul, AlgHom.commutes, mul_pow, mul_assoc]

end Langlands.Endoscopy.Weighted.DiagonalPencil
