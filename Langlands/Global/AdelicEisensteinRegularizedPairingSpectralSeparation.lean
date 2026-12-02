import Langlands.Algebra.EnvelopingCenterShiftCharpoly
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Separation by a monic central operator

An operator that is monic in one scalar parameter is invertible in a finite
coefficient algebra away from a closed exceptional set. Along a real line where
that parameter varies and the coefficients stay fixed, the exceptional set is finite.
-/

noncomputable section

open Filter Polynomial
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Algebra.EnvelopingCharacterShift

/-- Scalar observations of a shifted centre element are continuous when each evaluation of
the shifting Lie-algebra character is continuous. -/
theorem continuous_centerShift_observation {E L D : Type*} [TopologicalSpace E]
    [LieRing L] [LieAlgebra ℂ L] [Ring D] [Algebra ℂ D]
    (μ : E → L →ₗ[ℂ] ℂ) (hbr : ∀ y : E, ∀ X Y : L, μ y ⁅X, Y⁆ = 0)
    (hμ : ∀ X : L, Continuous fun y => μ y X)
    (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] D)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (ℓ : D →ₗ[ℂ] ℂ) :
    Continuous fun y => ℓ (π (centerShift (μ y) (hbr y) z)) := by
  let Z := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)
  let ℓ₀ : Z.toSubmodule →ₗ[ℂ] ℂ := ℓ.comp π.toLinearMap
  obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend (p := Z.toSubmodule) ℓ₀
  obtain ⟨q, hq⟩ := exists_mvPolynomial_shift_apply z.val ℓ'
  have heq (y : E) :
      MvPolynomial.aeval (fun X => μ y X) q = ℓ (π (centerShift (μ y) (hbr y) z)) := by
    rw [hq]
    exact LinearMap.congr_fun hℓ' (centerShift (μ y) (hbr y) z)
  simp_rw [← heq]
  clear heq hq
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply] using
      (continuous_const : Continuous (fun _ : E => a))
  | add p q hp hq =>
    simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p X hp =>
    simpa only [map_mul, MvPolynomial.aeval_X, Pi.mul_def] using hp.mul (hμ X)

/-- A polynomial relation with nonzero constant coefficient puts each vector satisfying
the relation in the image of the operator. One right factor works for every such vector. -/
theorem exists_mul_action_eq_self_of_power_relation {A V : Type*}
    [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (act : A →ₐ[ℂ] Module.End ℂ V) (u : A)
    {k : ℕ} (hk : 0 < k) (c : ℕ → ℂ) (hc : c 0 ≠ 0) :
    ∃ w : A, ∀ v : V,
      (∑ i ∈ Finset.range k, c i • act (u ^ i) v) = 0 → act (u * w) v = v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let a := ∑ i ∈ Finset.range n, c (i + 1) • u ^ i
  refine ⟨(-(c 0)⁻¹) • a, fun v h => ?_⟩
  have ha : act (u * a) v + c 0 • v = 0 := by
    rw [Finset.sum_range_succ'] at h
    simpa only [a, Finset.mul_sum, mul_smul_comm, ← pow_succ',
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pow_zero,
      map_one, Module.End.one_apply] using h
  rw [mul_smul_comm, map_smul, LinearMap.smul_apply, eq_neg_of_add_eq_zero_left ha,
    smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- A finite family of polynomial relations with nonzero constant coefficients gives one
right factor that inverts the operator on all the specified vectors. -/
theorem exists_mul_action_eq_self_of_finite_power_relations {I A V : Type*} [Fintype I]
    [CommRing A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (act : A →ₐ[ℂ] Module.End ℂ V) (u : A) (v : I → V)
    (k : I → ℕ) (c : I → ℕ → ℂ) (hk : ∀ i, 0 < k i) (hc : ∀ i, c i 0 ≠ 0)
    (hv : ∀ i, ∑ j ∈ Finset.range (k i), c i j • act (u ^ j) (v i) = 0) :
    ∃ w : A, ∀ i, act (u * w) (v i) = v i := by
  classical
  let p (i : I) := ofFn (k i) (fun j => c i j.val)
  let q := ∏ i, p i
  have hp0 (i : I) : (p i).coeff 0 ≠ 0 := by
    rw [ofFn_coeff_eq_val_of_lt _ (hk i)]
    exact hc i
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [coeff_zero_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp0 i
  have hsum (Q : ℂ[X]) {m : ℕ} (hm : Q.natDegree < m) (x : V) :
      act (aeval u Q) x = ∑ j ∈ Finset.range m, Q.coeff j • act (u ^ j) x := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' hm]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def,
      map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hp (i : I) : act (aeval u (p i)) (v i) = 0 := by
    rw [hsum _ (ofFn_natDegree_lt (hk i) _) (v i), ← hv i]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ofFn_coeff_eq_val_of_lt _ (Finset.mem_range.mp hj)]
  have hq (i : I) : act (aeval u q) (v i) = 0 := by
    have he : q = (∏ j ∈ Finset.univ.erase i, p j) * p i :=
      (Finset.prod_erase_mul Finset.univ p (Finset.mem_univ i)).symm
    rw [he, map_mul, map_mul, Module.End.mul_apply, hp, map_zero]
  obtain ⟨w, hw⟩ := exists_mul_action_eq_self_of_power_relation act u
    (Nat.succ_pos q.natDegree) q.coeff hq0
  exact ⟨w, fun i => hw (v i) ((hsum q (Nat.lt_succ_self _) (v i)).symm.trans (hq i))⟩

/-- Evaluating the product of finitely many monic operator polynomials gives a single
monic expression in the common scalar. -/
theorem exists_monic_expression_of_finset_prod {I A : Type*} [Fintype I] [CommRing A]
    [Algebra ℂ A] (k : I → ℕ) (z : ∀ i, Fin (k i) → A) :
    ∃ (n : ℕ) (a : Fin n → A), ∀ s : ℂ,
      ∏ i, (s ^ k i • (1 : A) + ∑ j : Fin (k i), s ^ j.val • z i j) =
        s ^ n • (1 : A) + ∑ j : Fin n, s ^ j.val • a j := by
  let p (i : I) : A[X] := X ^ k i + ∑ j : Fin (k i), C (z i j) * X ^ j.val
  let q := ∏ i, p i
  have hp (i : I) : (p i).Monic := monic_X_pow_add (degree_sum_fin_lt (z i))
  have hq : q.Monic := monic_prod_of_monic _ _ fun i _ => hp i
  refine ⟨q.natDegree, fun j => q.coeff j.val, fun s => ?_⟩
  let x := algebraMap ℂ A s
  have he (i : I) : (p i).eval x = s ^ k i • (1 : A) + ∑ j : Fin (k i), s ^ j.val • z i j := by
    simp only [p, eval_add, eval_pow, eval_X, eval_finsetSum, eval_C_mul,
      Algebra.smul_def, x, map_pow, mul_one]
    simp only [mul_comm]
  calc
    _ = q.eval x := by simp only [← he, q, eval_prod]
    _ = _ := by
      conv_lhs => rw [hq.as_sum]
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_C_mul,
        Algebra.smul_def, x, map_pow, mul_one]
      simp only [mul_comm]

private theorem exists_det_polynomial_monic_matrix {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (A : Fin n → Matrix I I ℂ) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ s : ℂ,
      p.eval s = (s ^ n • (1 : Matrix I I ℂ) + ∑ j : Fin n, s ^ j.val • A j).det := by
  let M (s : ℂ) := s ^ n • (1 : Matrix I I ℂ) + ∑ j : Fin n, s ^ j.val • A j
  let B : Matrix I I (Polynomial ℂ) := fun i k =>
    X ^ n * C ((1 : Matrix I I ℂ) i k) + ∑ j : Fin n, X ^ j.val * C (A j i k)
  let p := B.det
  have heval (s : ℂ) : p.eval s = (M s).det := by
    have hB : B.map (evalRingHom s) = M s := by
      ext i k
      change (B i k).eval s = (M s) i k
      simp only [B, M, eval_add, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C,
        Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact ((evalRingHom s).map_det B).trans (congrArg Matrix.det hB)
  refine ⟨p, ?_, heval⟩
  intro hp
  let R (s : ℂ) := (1 : Matrix I I ℂ) + ∑ j : Fin n, s ^ (n - j.val) • A j
  have hscaled (s : ℂ) (hs : s ≠ 0) : R s = s ^ n • M s⁻¹ := by
    simp only [R, M, smul_add, Finset.smul_sum, smul_smul, ← mul_pow, mul_inv_cancel₀ hs,
      one_pow, one_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_sub₀ s hs j.isLt.le, inv_pow]
  have hR : Continuous (fun s : ℂ => (R s).det) := by
    apply Continuous.matrix_det
    exact continuous_const.add
      (continuous_finsetSum _ fun j _ => (continuous_id.pow (n - j.val)).smul continuous_const)
  have hevent : (fun s : ℂ => (R s).det) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hM : (M s⁻¹).det = 0 := by simp [← heval, hp]
    rw [hscaled s hs, Matrix.det_smul, hM, mul_zero]
  have hzero : (R 0).det = 0 := tendsto_nhds_unique
    (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hevent.symm)
  have hRzero : R 0 = 1 := by
    have hsum : (∑ j : Fin n, (0 : ℂ) ^ (n - j.val) • A j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [zero_pow (Nat.sub_ne_zero_of_lt j.isLt), zero_smul]
    simp [R, hsum]
  simp [hRzero] at hzero

private theorem exists_mul_map_eq_one_of_isUnit {A D : Type*} [Ring A] [Ring D]
    [Algebra ℂ A] [Algebra ℂ D] [Module.Finite ℂ D]
    (f : A →ₐ[ℂ] D) (u : A) (hu : IsUnit (f u)) : ∃ w, f (u * w) = 1 := by
  let m := Algebra.lmul ℂ f.range (f.rangeRestrict u)
  have hinj : Function.Injective m := by
    intro a b hab
    apply Subtype.ext
    exact hu.mul_left_cancel (congrArg Subtype.val hab)
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  obtain ⟨w, hw⟩ := f.mem_range.mp a.property
  refine ⟨w, ?_⟩
  rw [map_mul, hw]
  exact congrArg Subtype.val ha

/-- A monic central operator has a right inverse after applying the coefficient
map outside a closed exceptional set with relatively dense complement in `Y`.
Continuity of the lower coefficients is tested by scalar linear observations.
The image of a fixed line in `Y` varies the monic variable alone. -/
def MonicCenterOperatorSeparationStatement : Prop :=
  ∀ {E₁ E₂ A D : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace E₂]
    [Ring A] [Ring D] [Algebra ℂ A] [Algebra ℂ D] [Module.Finite ℂ D]
    (Y : Set (E₁ × E₂)) (v : E₁),
    (∀ y ∈ Y, ∀ t : ℝ, (y.1 + t • v, y.2) ∈ Y) →
    ∀ (κ₀ : ℂ) (κ : E₁ →L[ℝ] ℂ), κ v ≠ 0 →
    ∀ {n : ℕ} (z : Fin n → A) (f : E₂ → A →ₐ[ℂ] D),
    (∀ i (L : D →ₗ[ℂ] ℂ), Continuous fun y => L (f y (z i))) →
    ∃ Z : Set (E₁ × E₂), IsClosed Z ∧ Y ⊆ closure (Y \ Z) ∧
      ∀ y ∉ Z, let s := κ₀ + κ y.1
        ∃ w : A, f y.2 ((s ^ n • (1 : A) + ∑ i : Fin n, s ^ i.val • z i) * w) = 1

theorem exists_closed_exception_of_monic_center_operator : MonicCenterOperatorSeparationStatement := by
  classical
  intro E₁ E₂ A D _ _ _ _ _ _ _ _ Y v hline κ₀ κ hκ n z f hf
  let b := Module.finBasis ℂ D
  let entry := (LinearMap.toMatrix b b).toLinearMap.comp (Algebra.lmul ℂ D).toLinearMap
  let B (y : E₂) (i : Fin n) := entry (f y (z i))
  let M (y : E₁ × E₂) :=
    (κ₀ + κ y.1) ^ n • (1 : Matrix (Fin (Module.finrank ℂ D)) _ ℂ) +
      ∑ i : Fin n, (κ₀ + κ y.1) ^ i.val • B y.2 i
  let Z := {y : E₁ × E₂ | (M y).det = 0}
  have hB (i : Fin n) : Continuous (fun y => B y i) := by
    apply continuous_matrix
    intro j k
    exact hf i ((LinearMap.proj k).comp ((LinearMap.proj j).comp entry))
  have hM : Continuous M := by
    have hc : Continuous (fun y : E₁ × E₂ => κ₀ + κ y.1) :=
      continuous_const.add (κ.continuous.comp continuous_fst)
    exact ((hc.pow n).smul continuous_const).add
      (continuous_finsetSum _ fun i _ => (hc.pow i.val).smul ((hB i).comp continuous_snd))
  refine ⟨Z, isClosed_eq hM.matrix_det continuous_const, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, heval⟩ := exists_det_polynomial_monic_matrix (B y.2)
    let line (t : ℝ) : E₁ × E₂ := (y.1 + t • v, y.2)
    have hcont : Continuous line :=
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
    let s (t : ℝ) := κ₀ + κ (line t).1
    have hs : Function.Injective s := by
      intro t t' heq
      change κ₀ + κ (y.1 + t • v) = κ₀ + κ (y.1 + t' • v) at heq
      simp only [map_add, map_smul, Complex.real_smul] at heq
      exact Complex.ofReal_injective (mul_right_cancel₀ hκ (add_left_cancel (add_left_cancel heq)))
    let bad := s ⁻¹' {r : ℂ | p.IsRoot r}
    have hfinite : bad.Finite := (Polynomial.finite_setOfPred_isRoot hp).preimage hs.injOn
    have hd := (dense_univ : Dense (Set.univ : Set ℝ)).sdiff_finite hfinite
    have hmaps : Set.MapsTo line (Set.univ \ bad) (Y \ Z) := by
      intro t ht
      refine ⟨hline y hy t, ?_⟩
      change (M (line t)).det ≠ 0
      rw [← heval (s t)]
      exact ht.2
    simpa only [line, zero_smul, add_zero] using map_mem_closure hcont (hd 0) hmaps
  · intro y hy s
    let u : A := s ^ n • (1 : A) + ∑ i : Fin n, s ^ i.val • z i
    have hm : entry (f y.2 u) = M y := by
      have hone : entry (1 : D) = 1 := by
        change LinearMap.toMatrix b b (Algebra.lmul ℂ D 1) = 1
        rw [map_one, LinearMap.toMatrix_one]
      simp only [u, s, M, B, map_add, map_one, map_smul, map_sum, hone]
    apply exists_mul_map_eq_one_of_isUnit (f y.2) u
    apply (Algebra.lmul_isUnit_iff (R := ℂ)).mp
    apply (LinearMap.isUnit_iff_isUnit_det (Algebra.lmul ℂ D (f y.2 u))).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← LinearMap.det_toMatrix b]
    change (entry (f y.2 u)).det ≠ 0
    rw [hm]
    exact hy

end Langlands.Global
