import Langlands.Endoscopy.Weighted.AffineFamily

/-! # Rank of the first jets of a doubled affine family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.AffineFamily
open MvPolynomial

set_option maxHeartbeats 900000

universe u r v w a b c e
variable {τ : Type e} {ξ : Type w} {ι : Type v} {K : Type u} {Ω : Type c}
    [Field K] [Field Ω] [Algebra K Ω]

private theorem independent_pair [Fintype τ] (M V : τ → (ι ⊕ ι) → Ω) {t u : Ω}
    (hM : LinearIndependent Ω (fun i j => M i (.inl j))) (hu : u ≠ 0)
    (hm : ∀ i j, M i (.inr j) = t * M i (.inl j))
    (hv : ∀ i j, V i (.inr j) = u * M i (.inl j) + t * V i (.inl j)) :
    LinearIndependent Ω (Sum.elim V M) := by
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro w hw
  have he (j : ι ⊕ ι) : (∑ i, w (.inl i) * V i j) + ∑ i, w (.inr i) * M i j = 0 := by
    simpa only [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] using congrFun hw j
  have hx : ∀ i, w (.inl i) = 0 := by
    apply hM (fun i => w (.inl i))
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h := he (.inr j)
    simp_rw [hm, hv, mul_add, mul_left_comm (w _) u, mul_left_comm (w _) t,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [add_assoc, ← mul_add, he, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hu
  have hy : ∀ i, w (.inr i) = 0 := by
    apply hM (fun i => w (.inr i))
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hx, zero_mul,
      Finset.sum_const_zero, zero_add] using he (.inl j)
  exact fun i => Sum.rec hx hy i

variable (A : AffineFamily τ ξ ι K) [Fintype ξ] (v : ξ → MvPolynomial ξ K)

/-- One affine family collecting velocities first and values second. -/
def contact : AffineFamily (τ ⊕ τ) ξ ι K where
  base := Sum.elim (A.velocity v).base A.base
  coeff := Sum.elim (A.velocity v).coeff A.coeff

variable [Fintype τ] {z : ξ → Ω} (a : ξ)

omit [Fintype ξ] in
theorem double_independent
    (h : LinearIndependent Ω (fun i j => aeval z (A.coeff i j))) :
    LinearIndependent Ω (fun i j => aeval z ((A.double a).coeff i j)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro w hw
  apply h w
  funext j
  simpa only [Finset.sum_apply, Pi.smul_apply, double, Sum.elim_inl, Pi.zero_apply]
    using congrFun hw (.inl j)

theorem contact_independent
    (h : LinearIndependent Ω (fun i j => aeval z (A.coeff i j))) (hu : aeval z (v a) ≠ 0) :
    LinearIndependent Ω (fun i j => aeval z (((A.double a).contact v).coeff i j)) := by
  have he : (fun i j => aeval z (((A.double a).contact v).coeff i j)) =
      Sum.elim (fun i j => aeval z (((A.double a).velocity v).coeff i j))
        (fun i j => aeval z ((A.double a).coeff i j)) := by
    funext i; cases i <;> rfl
  rw [he]
  apply independent_pair _ _ (t := z a) h hu
  · intro i j
    simp only [double, Sum.elim_inr, Sum.elim_inl, map_mul, aeval_X]
  · intro i j
    simp only [velocity, double, Sum.elim_inr, Sum.elim_inl, along_X_mul, map_mul, map_add, aeval_X]

variable [Fintype ι] {k : Type r} [Field k] [Algebra k K] [Algebra.IsAlgebraic k K]

/-- The full-rank test reduces to the original value rows, algebraicity of
chart points, and a nonvanishing component of the vector field. -/
theorem fullRank_double {σ : Type a} (g : σ → MvPolynomial ξ K) (u₀ B : MvPolynomial ξ K)
    (h : ∀ (L : Type b) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
      (x : ξ → L), (∀ i, aeval x (g i) = 0) → aeval x u₀ ≠ 0 →
      LinearIndependent L (fun i j => aeval x (A.coeff i j)) ∧
      (aeval x B = 0 → ∀ i, IsAlgebraic (Algebra.adjoin k (∅ : Set L)) (x i)) ∧
      (aeval x B ≠ 0 → aeval x (v a) ≠ 0 ∧
        ∀ i, IsAlgebraic (Algebra.adjoin k ({x a} : Set L)) (x i))) :
    PolynomialJet.FullRank.{u,r,v,w,a,b,e} ((A.double a).jet v)
      (fun i => rename Sum.inl (g i)) (rename Sum.inl u₀) (rename Sum.inl B) k := by
  intro L _ _ _ _ y x p hg hu
  have he (q : MvPolynomial ξ K) : aeval p (rename Sum.inl q) = aeval x q :=
    aeval_rename Sum.inl p q
  simp only [he] at hg hu ⊢
  obtain ⟨hr, hf, ht⟩ := h L x hg hu
  constructor
  · intro hB
    exact (A.double a).generic (hf hB) (A.double_independent a hr) y
  · intro hB
    obtain ⟨hv, hx⟩ := ht hB
    refine ⟨x a, ?_⟩
    have eq : Sum.elim (fun i => aeval p (((A.double a).jet v).velocity i))
        (fun i => aeval p (((A.double a).jet v).value i)) =
        fun i => aeval p (((A.double a).contact v).polynomial i) := by
      funext i; cases i <;> rfl
    rw [eq]
    exact ((A.double a).contact v).generic hx (A.contact_independent v a hr hv) y

end Langlands.Endoscopy.Weighted.AffineFamily
