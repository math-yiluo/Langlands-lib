import Langlands.Algebra.AffineJet.FirstOrderProof
import Langlands.Algebra.AffineJet.JetKernelProof

/-! # Lifting along polynomial maps over power series by Newton iteration -/

noncomputable section

namespace Langlands.AffineJet

open PowerSeries

universe u w

namespace Lifting

open JetKernel

variable {k : Type u} {J : Type w}

theorem eq_zero_of_forall_X_pow_dvd [CommRing k] {φ : PowerSeries k}
    (h : ∀ n, (X : PowerSeries k) ^ n ∣ φ) : φ = 0 := by
  ext m
  simpa using (X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)

theorem order_eq_of_X_pow_dvd_sub [CommRing k] {φ ψ : PowerSeries k} {d M : ℕ}
    (hφ : φ.order = d) (hdM : d < M) (h : (X : PowerSeries k) ^ M ∣ ψ - φ) :
    ψ.order = d := by
  have hc : ∀ i, i < M → coeff i ψ = coeff i φ := by
    intro i hi
    have := X_pow_dvd_iff.mp h i hi
    rwa [map_sub, sub_eq_zero] at this
  rw [order_eq_nat] at hφ ⊢
  refine ⟨by rw [hc d hdM]; exact hφ.1, fun i hi => ?_⟩
  rw [hc i (hi.trans hdM)]
  exact hφ.2 i hi

theorem det_sub_dvd [CommRing k] [Fintype J] [DecidableEq J]
    {A B : Matrix J J (PowerSeries k)} {M : ℕ}
    (h : ∀ i j, (X : PowerSeries k) ^ M ∣ A i j - B i j) :
    (X : PowerSeries k) ^ M ∣ A.det - B.det := by
  set I := Ideal.span {(X : PowerSeries k) ^ M}
  have hAB : (Ideal.Quotient.mk I).mapMatrix A = (Ideal.Quotient.mk I).mapMatrix B := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact h i j
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det, hAB]

/-- The coefficients up to and including degree `d` of the Jacobian determinant
are constant on the congruence class modulo `X ^ M`, so its order stays `d`. -/
theorem jacobianOrder_eq_of_dvd_sub [CommRing k] [Fintype J] [DecidableEq J]
    {f : J → MvPolynomial J (PowerSeries k)} {x x' : J → PowerSeries k} {d M : ℕ}
    (hd : jacobianOrder f x = d) (hdM : d < M)
    (h : ∀ j, (X : PowerSeries k) ^ M ∣ x' j - x j) :
    jacobianOrder f x' = d :=
  order_eq_of_X_pow_dvd_sub hd hdM (det_sub_dvd fun _ _ => FirstOrder.eval_sub_dvd h _)

/-- One Newton step: the error improves from `X ^ (2 * M + n)` to `X ^ (2 * M + n + 1)` by a
correction divisible by `X ^ (M + n + 1)`. -/
theorem newton_step [Field k] [Fintype J] [DecidableEq J]
    (f : J → MvPolynomial J (PowerSeries k)) (x y : J → PowerSeries k) (d M n : ℕ)
    (hd : jacobianOrder f x = d) (hdM : d < M)
    (x' : J → PowerSeries k) (hx' : ∀ j, (X : PowerSeries k) ^ M ∣ x' j - x j)
    (hy : ∀ j, (X : PowerSeries k) ^ (2 * M + n) ∣ y j - evalArc f x' j) :
    ∃ x'' : J → PowerSeries k, (∀ j, (X : PowerSeries k) ^ (M + n + 1) ∣ x'' j - x' j) ∧
      ∀ j, (X : PowerSeries k) ^ (2 * M + (n + 1)) ∣ y j - evalArc f x'' j := by
  have hd' : (jacobianAt f x').det.order = d := jacobianOrder_eq_of_dvd_sub hd hdM hx'
  obtain ⟨B, hB, -⟩ := exists_mul_eq_X_pow hd'
  obtain ⟨K, hK⟩ : ∃ K, d + K = 2 * M + n := ⟨2 * M + n - d, by omega⟩
  obtain ⟨δ, hδ, hJδ⟩ := exists_mulVec_eq hB K (y - evalArc f x')
    (by intro j; rw [hK]; exact hy j)
  refine ⟨x' + δ, fun j => ?_, fun j => ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left]
    exact (pow_dvd_pow _ (by omega)).trans (hδ j)
  · have h1 := firstOrder k J J f x' δ K hδ j
    have e : y j - evalArc f (x' + δ) j =
        -(evalArc f (x' + δ) j - evalArc f x' j - (jacobianAt f x').mulVec δ j) := by
      rw [hJδ]
      simp only [Pi.sub_apply]
      ring
    rw [e, dvd_neg]
    exact (pow_dvd_pow _ (by omega)).trans h1

/-- Newton iteration converges: an approximate solution modulo `X ^ (2 * M)` congruent to `x`
modulo `X ^ M` is corrected to an exact solution, still congruent to `x` modulo `X ^ M`. -/
theorem newton_limit [Field k] [Fintype J] [DecidableEq J]
    (f : J → MvPolynomial J (PowerSeries k)) (x y : J → PowerSeries k) (d M : ℕ)
    (hd : jacobianOrder f x = d) (hdM : d < M)
    (x₀ : J → PowerSeries k) (hx₀ : ∀ j, (X : PowerSeries k) ^ M ∣ x₀ j - x j)
    (hy : ∀ j, (X : PowerSeries k) ^ (2 * M) ∣ y j - evalArc f x₀ j) :
    ∃ x' : J → PowerSeries k, (∀ j, (X : PowerSeries k) ^ M ∣ x' j - x j) ∧
      evalArc f x' = y := by
  let P : ℕ → (J → PowerSeries k) → Prop := fun n z =>
    (∀ j, (X : PowerSeries k) ^ M ∣ z j - x j) ∧
      ∀ j, (X : PowerSeries k) ^ (2 * M + n) ∣ y j - evalArc f z j
  have step : ∀ n z, P n z → ∃ z', (∀ j, (X : PowerSeries k) ^ (M + n + 1) ∣ z' j - z j) ∧
      P (n + 1) z' := by
    intro n z hz
    obtain ⟨z', h1, h2⟩ := newton_step f x y d M n hd hdM z hz.1 hz.2
    refine ⟨z', h1, fun j => ?_, h2⟩
    have := dvd_add ((pow_dvd_pow (X : PowerSeries k) (by omega : M ≤ M + n + 1)).trans (h1 j))
      (hz.1 j)
    simpa using this
  choose g hg1 hg2 using step
  let s : (n : ℕ) → {z // P n z} := fun n => Nat.rec (motive := fun n => {z // P n z})
    ⟨x₀, hx₀, by simpa using hy⟩ (fun n z => ⟨g n z.1 z.2, hg2 n z.1 z.2⟩) n
  have hs : ∀ n j, (X : PowerSeries k) ^ (M + n + 1) ∣ (s (n + 1)).1 j - (s n).1 j :=
    fun n j => hg1 n (s n).1 (s n).2 j
  have chain : ∀ n m, n ≤ m → ∀ j, (X : PowerSeries k) ^ (n + 1) ∣ (s m).1 j - (s n).1 j := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro j; simp
    | succ m hnm ih =>
      intro j
      have := dvd_add ((pow_dvd_pow (X : PowerSeries k) (by omega : n + 1 ≤ M + m + 1)).trans
        (hs m j)) (ih j)
      simpa using this
  -- From step `r` onward the coefficient of degree `r` is constant.
  let x' : J → PowerSeries k := fun j => PowerSeries.mk fun r => coeff r ((s r).1 j)
  have hlim : ∀ n j, (X : PowerSeries k) ^ (n + 1) ∣ x' j - (s n).1 j := by
    intro n j
    rw [X_pow_dvd_iff]
    intro r hr
    have := X_pow_dvd_iff.mp (chain r n (by omega) j) r (Nat.lt_succ_self r)
    simp only [map_sub, sub_eq_zero, x', coeff_mk] at this ⊢
    exact this.symm
  refine ⟨x', fun j => ?_, ?_⟩
  · have := dvd_add ((pow_dvd_pow (X : PowerSeries k) (Nat.le_succ M)).trans (hlim M j))
      ((s M).2.1 j)
    simpa using this
  · funext j
    rw [← sub_eq_zero]
    refine (eq_zero_of_forall_X_pow_dvd fun n => ?_)
    have h1 : (X : PowerSeries k) ^ n ∣ y j - evalArc f (s n).1 j :=
      (pow_dvd_pow _ (by omega)).trans ((s n).2.2 j)
    have h2 : (X : PowerSeries k) ^ n ∣ evalArc f (s n).1 j - evalArc f x' j :=
      FirstOrder.eval_sub_dvd (fun i => (pow_dvd_pow _ (Nat.le_succ n)).trans
        ((dvd_sub_comm).mp (hlim n i))) _
    rw [dvd_sub_comm]
    simpa using dvd_add h1 h2

end Lifting

open Lifting JetKernel in
/-- **GKM, Lemma 10.3.1.** On a congruence class of depth `M` greater than the
Jacobian order `d`, the polynomial map and its affine linearization have the
same image. This image contains the congruence class of depth `M + d` at `f(x)`. -/
theorem polynomialLifting : PolynomialLiftingStatement.{u, w} := by
  intro k J _ _ _ f x d M hd hdM
  obtain ⟨B, hB, -⟩ := exists_mul_eq_X_pow (A := jacobianAt f x) hd
  have himage : evalArc f '' {x' | ∀ j, (X : PowerSeries k) ^ M ∣ x' j - x j} =
      {y | ∃ h : J → PowerSeries k, (∀ j, (X : PowerSeries k) ^ M ∣ h j) ∧
        y = evalArc f x + (jacobianAt f x).mulVec h} := by
    ext y
    constructor
    · rintro ⟨x', hx', rfl⟩
      have hr := fun j => firstOrder k J J f x (x' - x) M hx' j
      simp only [add_sub_cancel] at hr
      obtain ⟨h₁, hh₁, hJh₁⟩ := exists_mulVec_eq hB (2 * M - d)
        (fun j => evalArc f x' j - evalArc f x j - (jacobianAt f x).mulVec (x' - x) j)
        (fun j => by rw [show d + (2 * M - d) = 2 * M by omega]; exact hr j)
      refine ⟨(x' - x) + h₁,
        fun j => dvd_add (hx' j) ((pow_dvd_pow _ (by omega)).trans (hh₁ j)), ?_⟩
      rw [Matrix.mulVec_add, hJh₁]
      funext j
      simp only [Pi.add_apply]
      ring
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨x', hx', hfx'⟩ := newton_limit f x (evalArc f x + (jacobianAt f x).mulVec h) d M
        hd hdM (x + h) (by simpa using hh) (fun j => by
          have := firstOrder k J J f x h M hh j
          rw [← dvd_neg]
          convert this using 1
          simp only [Pi.add_apply]
          ring)
      exact ⟨x', hx', hfx'⟩
  refine ⟨himage, ?_⟩
  rw [himage]
  intro y hy
  obtain ⟨h, hh, hJh⟩ := exists_mulVec_eq hB M (y - evalArc f x)
    (fun j => by rw [add_comm]; exact hy j)
  exact ⟨h, hh, by rw [hJh]; abel⟩

end Langlands.AffineJet
