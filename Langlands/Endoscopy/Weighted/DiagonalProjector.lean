import Langlands.Endoscopy.Weighted.DiagonalPiece
import Langlands.Endoscopy.Weighted.DiagonalJetDescent
import Mathlib.Algebra.Ring.GeomSum

/-! # Uniform homogeneous interpolation on a marked fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} {P : DiagonalPencil k K n} {s r : Bool}

theorem Piece.prod {m : ℕ} {ι : Type*} {S : Finset ι} {a : ι → P.Patch s} {b : ι → P.Patch r}
    (h : ∀ i ∈ S, P.Piece s r m (a i) (b i)) :
    P.Piece s r (S.card * m) (∏ i ∈ S, a i) (∏ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Piece.constant (P := P) (s := s) (r := r) 1)
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.succ_mul, Nat.add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

namespace FibrePoint
variable (o : P.FibrePoint s) (σ : Gal(K/k))

/-- A normalized geometric sum selecting the given value of one root coordinate. -/
def projector : P.Patch s :=
  algebraMap K _ (n : K)⁻¹ * ∑ j ∈ Finset.range n,
    (algebraMap K _ (o.val ((P.chart s).z n σ))⁻¹ * (P.chart s).z n σ) ^ j

theorem projector_piece (r : Bool) :
    ∃ y, P.Piece s r (n - 1) (o.projector σ) y := by
  let c := (o.val ((P.chart s).z n σ))⁻¹
  let w := algebraMap K _ c * (P.chart r).z n σ
  refine ⟨algebraMap K _ (n : K)⁻¹ * ∑ j ∈ Finset.range n, w ^ j * (P.chart r).t n ^ (n-1-j),
    Piece.constant_mul (Piece.sum ?_) _⟩
  intro j hj
  have h := ((((Piece.root (P := P) (s := s) (r := r) σ).constant_mul c).pow j).pad (n-1-j))
  rw [one_mul, Nat.add_sub_of_le (show j ≤ n - 1 from by have := Finset.mem_range.mp hj; omega)] at h
  exact h

variable [NeZero n]

theorem root_pow : o.val ((P.chart s).z n σ) ^ n = (P.chart s).a σ := by
  rw [← map_pow, DiagonalChart.z_pow, DiagonalChart.rhs, map_add, map_mul, map_pow,
    o.property, zero_pow (NeZero.ne n), mul_zero, add_zero, AlgHom.commutes]
  rfl

theorem root_ne : o.val ((P.chart s).z n σ) ≠ 0 := by
  intro h
  apply (P.chart s).ne σ
  rw [← o.root_pow σ, h, zero_pow (NeZero.ne n)]

theorem projector_self : o.val (o.projector σ) = 1 := by
  simp [projector, inv_mul_cancel₀ (o.root_ne σ), inv_mul_cancel₀ P.primitive.neZero'.out]

theorem projector_zero (p : P.FibrePoint s)
    (h : o.val ((P.chart s).z n σ) ≠ p.val ((P.chart s).z n σ)) : p.val (o.projector σ) = 0 := by
  let x := (o.val ((P.chart s).z n σ))⁻¹ * p.val ((P.chart s).z n σ)
  have hx : x ^ n = 1 := by
    unfold x
    rw [mul_pow, inv_pow, o.root_pow σ, p.root_pow σ,
      inv_mul_cancel₀ ((P.chart s).ne σ)]
  have hn : x ≠ 1 := by
    intro he
    exact h ((inv_mul_eq_one₀ (o.root_ne σ)).mp he)
  have hz : ∑ j ∈ Finset.range n, x ^ j = 0 := by
    apply (mul_eq_zero.mp ((geom_sum_mul x n).trans (sub_eq_zero.mpr hx))).resolve_right
    exact sub_ne_zero.mpr hn
  simp only [projector, map_mul, map_sum, map_pow, AlgHom.commutes, Algebra.algebraMap_self_apply]
  exact (congrArg ((n : K)⁻¹ * ·) hz).trans (mul_zero _)

/-- Multiplying the coordinate indicators separates the split fibre. -/
theorem bounded_delta (r : Bool) : ∃ x y, P.Piece s r (Module.finrank k K * (n - 1)) x y ∧
    o.val x = 1 ∧ ∀ p : P.FibrePoint s, p ≠ o → p.val x = 0 := by
  classical
  choose b hb using fun τ => o.projector_piece τ r
  have h := Piece.prod (S := Finset.univ) (fun τ _ => hb τ)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at h
  refine ⟨_, _, h, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun τ _ => o.projector_self τ
  · intro p hp
    obtain ⟨τ, hτ⟩ : ∃ τ, o.val ((P.chart s).z n τ) ≠ p.val ((P.chart s).z n τ) := by
      by_contra! he
      exact hp (Subtype.ext ((P.chart s).hom_ext n (o.property.trans p.property.symm) he).symm)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ τ) (o.projector_zero τ p hτ)

theorem bounded_interpolate (r : Bool) (v : P.FibrePoint s → K) :
    ∃ x y, P.Piece s r (Module.finrank k K * (n - 1)) x y ∧ ∀ p : P.FibrePoint s, p.val x = v p := by
  classical
  let := Fintype.ofFinite (P.FibrePoint s)
  choose a b h ha hb using fun p : P.FibrePoint s => p.bounded_delta r
  refine ⟨_, _, Piece.sum (S := Finset.univ) (fun p _ => (h p).constant_mul (v p)), fun p => ?_⟩
  rw [map_sum, Finset.sum_eq_single p]
  · simp [ha]
  · intro q _ hq
    simp [hb q p hq.symm]
  · simp

/-- Taking the trace with a scalar of trace one keeps the same homogeneous degree. -/
theorem Rational.bounded_interpolate {v : P.FibrePoint s → K} (hv : Rational v) (r : Bool) :
    ∃ (x : P.rationalPatch s) (y : P.rationalPatch r),
      P.Piece s r (Module.finrank k K * (n - 1)) x.val y.val ∧ ∀ p : P.FibrePoint s, p.val x.val = v p := by
  obtain ⟨a, b, h, ha⟩ := FibrePoint.bounded_interpolate r v
  obtain ⟨c, hc⟩ := Algebra.trace_surjective k K 1
  refine ⟨(P.descent s).trace (algebraMap K _ c * a), (P.descent r).trace (algebraMap K _ c * b),
    (h.constant_mul c).trace, fun p => ?_⟩
  have ht (τ : Gal(K/k)) : p.val (P.transport s τ a) = v p := by
    have he := (p.conjugate τ⁻¹).conjugate_transport τ a
    rwa [← conjugate_mul, mul_inv_cancel, conjugate_one, ha, hv.galois,
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at he
  change p.val (∑ τ : Gal(K/k), P.transport s τ (algebraMap K _ c * a)) = v p
  simp only [map_sum, map_mul, transport_base, AlgHom.commutes, ht]
  change (∑ τ : Gal(K/k), τ c * v p) = v p
  rw [← Finset.sum_mul, ← trace_eq_sum_automorphisms, hc, map_one, one_mul]

end FibrePoint
end Langlands.Endoscopy.Weighted.DiagonalPencil
