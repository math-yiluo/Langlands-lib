import Langlands.CommutativeAlgebra.MonogenicDiscriminantStatement

/-! # Computing a monogenic discriminant by evaluation at the roots -/

namespace Langlands.CommutativeAlgebra

universe u v

open Polynomial Finset Matrix Algebra
open scoped Matrix

private theorem discrEvaluation {R B S ι : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Field S] [Algebra R S] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (φ : ι → B →ₐ[R] S)
    (V : Matrix ι ι S) (hV : ∀ i j, V i j = φ i (b j)) (hdet : V.det ≠ 0) :
    algebraMap R S (Algebra.discr R b) = V.det ^ 2 := by
  have ht (x : B) : algebraMap R S (Algebra.trace R B x) = ∑ i, φ i x := by
    let M := (leftMulMatrix b x).map (algebraMap R S)
    have h : V * M = diagonal (fun i => φ i x) * V := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_apply, hV, ← map_mul]
      conv_rhs => rw [← b.sum_repr (x * b j), map_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [hV, map_smul, Algebra.smul_def, mul_comm]
      simp only [M, Matrix.map_apply, leftMulMatrix_eq_repr_mul]
    obtain ⟨U, hU⟩ := V.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
    have htrace : M.trace = ∑ i, φ i x := by
      rw [← hU] at h
      rw [← Matrix.trace_units_conj U M, h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.trace_diagonal]
    rw [trace_eq_matrix_trace b]
    simpa only [Matrix.trace, diag_apply, map_sum, M, Matrix.map_apply] using htrace
  have hm : (traceMatrix R b).map (algebraMap R S) = Vᵀ * V := by
    ext i j
    simp only [Matrix.map_apply, traceMatrix_apply, traceForm_apply, ht, map_mul,
      Matrix.mul_apply, Matrix.transpose_apply, hV]
  rw [Algebra.discr_def, RingHom.map_det, RingHom.mapMatrix_apply, hm, det_mul, det_transpose, sq]

private theorem signedVandermonde {n : ℕ} {S : Type*} [Field S] (z : Fin n → S) :
    (-1 : S) ^ (n * (n - 1) / 2) * (vandermonde z).det ^ 2 =
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (z i - z j) := by
  have hc : (∑ i : Fin n, (Ioi i).card) = n * (n - 1) / 2 := by
    rw [← Finset.sum_range_id, Finset.sum_range]
    exact Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun i => by
      simp [Fin.card_Ioi, Fin.revPerm, Fin.val_rev, Nat.sub_right_comm, Nat.sub_sub]
  rw [← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun j i => z i - z j),
    det_vandermonde, ← hc, ← prod_pow_eq_pow_sum, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow, ← Finset.prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by ring

private theorem derivProduct {n : ℕ} {S : Type*} [Field S] (F : Polynomial S)
    (hm : F.Monic) (hs : F.Splits) (hn : F.roots.Nodup)
    (z : Fin n → S) (hi : Function.Injective z) (hz : ∀ i, z i ∈ F.roots)
    (hfull : ∀ x ∈ F.roots, ∃ i, z i = x) :
    (F.roots.map F.derivative.eval).prod =
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (z i - z j) := by
  classical
  symm
  rw [← Finset.prod_mk _ hn]
  refine prod_bij (fun i _ => z i) (fun i _ => hz i) (fun i _ j _ he => hi he) ?_ ?_
  · intro x hx
    obtain ⟨i, rfl⟩ := hfull x hx
    exact ⟨i, mem_univ i, rfl⟩
  · intro i _
    rw [hs.eval_root_derivative hm (hz i), ← Finset.prod_mk _ (hn.erase _)]
    refine prod_bij (fun j _ => z j) ?_ (fun j _ k _ he => hi he) ?_ (fun _ _ => rfl)
    · intro j hj
      exact hn.mem_erase_iff.mpr ⟨hi.ne (by simpa using hj), hz j⟩
    · intro x hx
      obtain ⟨hne, hx⟩ := hn.mem_erase_iff.mp hx
      obtain ⟨j, rfl⟩ := hfull x hx
      exact ⟨j, by simpa using (show j ≠ i from fun h => hne (congrArg z h)), rfl⟩

private theorem compareDiscr {R S : Type*} [CommRing R] [IsDomain R]
    [Field S] [Algebra R S] (hinj : Function.Injective (algebraMap R S))
    (P : Polynomial R) (hm : P.Monic) (hp : 0 < P.natDegree)
    (hs : (P.map (algebraMap R S)).Splits) (hsep : (P.map (algebraMap R S)).Separable) :
    Algebra.discr R (AdjoinRoot.powerBasis' hm).basis = P.discr := by
  classical
  let F := P.map (algebraMap R S)
  have hn : F.roots.Nodup := nodup_roots hsep
  let s : Finset S := ⟨F.roots, hn⟩
  have hc : Fintype.card (Fin P.natDegree) = Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (hm.natDegree_map _).symm.trans hs.natDegree_eq_card_roots
  let e := Fintype.equivOfCardEq hc
  let z : Fin P.natDegree → S := fun i => e i
  have hi : Function.Injective z := Subtype.val_injective.comp e.injective
  have hz (i) : z i ∈ F.roots := (e i).property
  have hfull (x) (hx : x ∈ F.roots) : ∃ i, z i = x :=
    ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  have heval (i) : P.eval₂ (algebraMap R S) (z i) = 0 := by
    rw [eval₂_eq_eval_map]
    exact (mem_roots (hm.map (algebraMap R S)).ne_zero).mp (hz i)
  let φ (i) := AdjoinRoot.liftAlgHom P (Algebra.ofId R S) (z i) (heval i)
  have hV (i j) : vandermonde z i j = φ i ((AdjoinRoot.powerBasis' hm).basis j) := by
    symm
    refine (congrArg (φ i) ((AdjoinRoot.powerBasis' hm).basis_eq_pow j)).trans ?_
    rw [map_pow, AdjoinRoot.powerBasis'_gen, vandermonde_apply]
    exact congrArg (fun x : S => x ^ (j : ℕ))
      (AdjoinRoot.liftAlgHom_root P (Algebra.ofId R S) (z i) (heval i))
  apply hinj
  refine Eq.trans (discrEvaluation (ι := Fin P.natDegree) (AdjoinRoot.powerBasis' hm).basis φ
    (vandermonde z) hV (det_vandermonde_ne_zero_iff.mpr hi)) ?_
  apply mul_left_cancel₀ (pow_ne_zero (P.natDegree * (P.natDegree - 1) / 2)
    (neg_ne_zero.mpr (one_ne_zero (α := S))))
  rw [signedVandermonde, ← derivProduct F (hm.map _) hs hn z hi hz hfull]
  have hres := congrArg (algebraMap R S) (resultant_deriv (natDegree_pos_iff_degree_pos.mp hp))
  rw [← resultant_map_map, ← derivative_map, hm.leadingCoeff, mul_one,
    map_mul, map_pow, map_neg, map_one] at hres
  rw [← hres, ← hm.natDegree_map (algebraMap R S),
    resultant_eq_prod_eval _ _ _ (natDegree_derivative_le _) hs, (hm.map _).leadingCoeff,
    one_pow, one_mul]

/-- The trace discriminant agrees with the polynomial discriminant for a monic
polynomial separable over the fraction field. -/
theorem monogenicDiscriminant : MonogenicDiscriminantStatement.{u,v} := by
  intro R _ _ K _ _ _ P hm hp hs
  let S := AlgebraicClosure K
  let : Algebra R S := ((algebraMap K S).comp (algebraMap R K)).toAlgebra
  have hi : Function.Injective (algebraMap R S) := fun _ _ h =>
    IsFractionRing.injective R K ((algebraMap K S).injective h)
  apply compareDiscr (S := S) hi
    P hm hp (IsAlgClosed.splits _)
  have h := hs.map (f := algebraMap K S)
  rw [Polynomial.map_map] at h
  exact h

end Langlands.CommutativeAlgebra
