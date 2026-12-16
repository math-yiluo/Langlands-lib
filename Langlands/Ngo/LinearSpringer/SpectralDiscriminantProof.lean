import Langlands.Ngo.LinearSpringer.SpectralDiscriminant
import Langlands.Ngo.LinearSpringer.SpectralNormalizationProof
import Langlands.CommutativeAlgebra.PowerSeriesIndexProof
import Langlands.CommutativeAlgebra.ProductDiscriminantProof
import Langlands.CommutativeAlgebra.MonogenicDiscriminantProof
import Langlands.CommutativeAlgebra.TameBranchDiscriminantProof

/-! # Discriminant and colength of a spectral order -/

namespace Langlands.Ngo.LinearSpringer

open Langlands.CommutativeAlgebra

universe u

section Comparison

variable {R U V ι : Type*} [CommRing R] [IsDomain R] [CommRing U] [CommRing V]
  [Algebra R U] [Algebra R V] [Fintype ι] [DecidableEq ι]

private lemma trace_intertwine (M X Y : Matrix ι ι R) (hM : M.det ≠ 0)
    (h : M * X = Y * M) : X.trace = Y.trace := by
  apply mul_left_cancel₀ hM
  calc
    _ = (M.adjugate * (M * X)).trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul, Matrix.trace_smul,
        smul_eq_mul]
    _ = (Y * (M * M.adjugate)).trace := by
      rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_adjugate, mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul]

private lemma discr_comparison (b : Module.Basis ι R U) (c : Module.Basis ι R V)
    (f : U →ₐ[R] V) (hM : (LinearMap.toMatrix b c f.toLinearMap).det ≠ 0) :
    Algebra.discr R b = (LinearMap.toMatrix b c f.toLinearMap).det ^ 2 * Algebra.discr R c := by
  have ht (x : U) : Algebra.trace R U x = Algebra.trace R V (f x) := by
    rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace c]
    apply trace_intertwine _ _ _ hM
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply, ← LinearMap.toMatrix_comp,
      ← LinearMap.toMatrix_comp]
    exact congrArg (LinearMap.toMatrix b c) (LinearMap.ext fun y => map_mul f x y)
  calc
    _ = Algebra.discr R (f ∘ b) := by
      rw [Algebra.discr_def, Algebra.discr_def]
      congr 1
      ext i j
      rw [Algebra.traceMatrix_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        Algebra.traceForm_apply, ht, map_mul]
      rfl
    _ = _ := by
      have hm := Algebra.discr_of_matrix_vecMul (A := R) c (c.toMatrix (f ∘ b))
      rw [Module.Basis.toMatrix_map_vecMul] at hm
      have he : LinearMap.toMatrix b c f.toLinearMap = c.toMatrix (f ∘ b) := by
        ext i j
        rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
        rfl
      rw [he]
      exact hm

end Comparison

private lemma sum_pred {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    ∑ i, (n i - 1) = (∑ i, n i) - Fintype.card ι := by
  apply Nat.eq_sub_of_add_eq
  calc
    _ = ∑ i, (n i - 1 + 1) := by simp [Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hn i)

set_option maxHeartbeats 800000 in
private lemma normalization_basis {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p]
    (P : Polynomial (PowerSeries k)) (hm : P.Monic) (hp : 0 < P.natDegree)
    (hlt : P.natDegree < p) (hs : (genericPolynomial P).Separable) :
    ∃ c : Module.Basis (Fin P.natDegree) (PowerSeries k) (normalization P),
      (Algebra.discr (PowerSeries k) c).order = ↑(P.natDegree - Nat.card (Branch P)) := by
  classical
  obtain ⟨_, _, hr, _, _, ι, _, L, _, _, _, _, _, hL, hsum, e, d, _⟩ :=
    spectralNormalization P hm hp hs
  let D := fun i => ↥(integralClosure (PowerSeries k) (L i))
  have hfin (i : ι) := (hL i).1
  have hsep (i : ι) := (hL i).2.1
  have hfd (i : ι) : Module.Finite (PowerSeries k) (D i) := (hL i).2.2.2.2.1
  have hfree (i : ι) : Module.Free (PowerSeries k) (D i) := (hL i).2.2.2.2.2.1
  let b := fun i => Module.finBasis (PowerSeries k) (D i)
  let n := fun i => Module.finrank (LaurentSeries k) (L i)
  have hn (i : ι) : 0 < n i := (Module.finrank_pos_iff_of_free _ _).mpr inferInstance
  have hdisc (i : ι) : (Algebra.discr (PowerSeries k) (b i)).order = ↑(n i - 1) := by
    apply tameBranchDiscriminant p (L i)
    apply lt_of_le_of_lt _ hlt
    rw [← hsum]
    exact Finset.single_le_sum (f := n) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  let a := Pi.basis b
  let c := a.map e.symm.toLinearEquiv
  let j := Fintype.equivOfCardEq (α := Σ i, Fin (Module.finrank (PowerSeries k) (D i)))
    (β := Fin P.natDegree) (by rw [← Module.finrank_eq_card_basis c, hr, Fintype.card_fin])
  refine ⟨c.reindex j, ?_⟩
  have hc : Algebra.discr (PowerSeries k) c = Algebra.discr (PowerSeries k) a :=
    (Algebra.discr_eq_discr_of_algEquiv a e.symm).symm
  rw [Module.Basis.coe_reindex, Algebra.discr_reindex, hc, show a = Pi.basis b from rfl,
    productDiscriminant, PowerSeries.order_prod]
  simp_rw [hdisc]
  rw [← Nat.cast_sum, sum_pred n hn, ← Nat.card_congr d, Nat.card_eq_fintype_card, ← hsum]

/-- On a geometric disc in the tame range, the discriminant order is twice the colength
plus the rank minus the number of branches. -/
theorem spectralDiscriminant : SpectralDiscriminantStatement.{u} := by
  intro k _ _ p _ P hm hp hlt hs
  obtain ⟨c, hc⟩ := normalization_basis p P hm hp hlt hs
  let b : Module.Basis (Fin P.natDegree) (PowerSeries k) (B P) := (AdjoinRoot.powerBasis' hm).basis
  let f := orderToNormalization P hm
  have hi : Function.Injective f := (spectralOrder P hm hp hs).2.2.2.2.2.2.2.1
  obtain ⟨hfin, hlen, hord⟩ := powerSeriesIndex b c f.toLinearMap hi
  refine ⟨hfin, Module.length_ne_top_iff.mp ?_, hlen, ?_⟩
  · rw [hlen]
    exact ENat.natCast_ne_top _
  · have hdet : (LinearMap.toMatrix b c f.toLinearMap).det ≠ 0 := by
      apply PowerSeries.order_eq_top.not.mp
      rw [hord]
      exact ENat.natCast_ne_top _
    have hb : Algebra.discr (PowerSeries k) b = P.discr :=
      monogenicDiscriminant (LaurentSeries k) P hm hp hs
    rw [← hb, discr_comparison b c f hdet, PowerSeries.order_mul, pow_two,
      PowerSeries.order_mul, hord, hc, two_mul, Nat.cast_add, Nat.cast_add]
    rfl

end Langlands.Ngo.LinearSpringer
