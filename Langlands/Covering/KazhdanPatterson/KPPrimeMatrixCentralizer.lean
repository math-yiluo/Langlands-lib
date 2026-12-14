import Langlands.Algebra.IrreducibleCharpoly
import Langlands.BushnellKutzko.PureStratumTopNonsplitProof

/-! # The matrix centralizer of an irreducible element in prime dimension -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Matrix _root_.Polynomial

variable {k : Type*} [Field k] {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) k

theorem kpCentralizer_det_ne_zero {S B : Mat} (hir : Irreducible S.charpoly)
    (hc : Commute S B) (hne : B ≠ 0) : B.det ≠ 0 :=
  IrreducibleCharpoly.det_ne_zero_of_mul_eq_mul S B S hir hc.eq hne

/-- The centralizer of an irreducible matrix contains no nontrivial elements
of residue-characteristic power order in positive characteristic. -/
theorem kpCentralizer_pow_char {S U : Mat} (hir : Irreducible S.charpoly)
    (hc : Commute S U) (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    (hu : U ^ p ^ e = 1) : U = 1 := by
  by_contra hn
  have hd := kpCentralizer_det_ne_zero hir (hc.sub_right (Commute.one_right S)) (sub_ne_zero.mpr hn)
  have : Nonempty (Fin d) := by
    have h := hir.natDegree_pos
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    exact Fin.pos_iff_nonempty.mp h
  let : CharP Mat p := charP_of_injective_algebraMap (algebraMap k Mat).injective p
  have he : (U - 1) ^ p ^ e = 0 := by
    rw [sub_pow_char_pow_of_commute p e (Commute.one_right U), hu, one_pow, sub_self]
  exact pow_ne_zero (p ^ e) hd (by rw [← Matrix.det_pow, he, Matrix.det_zero])

private theorem minpoly_prime [NeZero d] {S B : Mat} (hir : Irreducible S.charpoly)
    (hc : Commute S B) : Prime (minpoly k B) := by
  have hint : IsIntegral k B := ⟨B.charpoly, B.charpoly_monic, Matrix.aeval_self_charpoly B⟩
  refine ⟨minpoly.ne_zero hint, minpoly.not_isUnit k B, ?_⟩
  intro f g hd
  have he : aeval B f * aeval B g = 0 := by
    obtain ⟨q,hq⟩ := hd
    rw [← map_mul, hq, map_mul, minpoly.aeval, zero_mul]
  by_cases hf : aeval B f = 0
  · exact Or.inl (minpoly.dvd k B hf)
  have ha : Commute S (aeval B f) := by
    clear he hf hd
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact hf.add_right hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
      exact Commute.mul_right (Algebra.commutes a S).symm (hc.pow_right n)
  have hdet := kpCentralizer_det_ne_zero hir ha hf
  right
  apply minpoly.dvd
  have h := congrArg (fun M => (aeval B f)⁻¹ * M) he
  rwa [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mul, mul_zero] at h

/-- A nonscalar matrix commuting with an irreducible matrix in prime dimension
has irreducible characteristic polynomial. -/
def KPPrimeMatrixCentralizer (k : Type*) [Field k] (d : ℕ) : Prop :=
  d.Prime → ∀ S B : Matrix (Fin d) (Fin d) k, Irreducible S.charpoly → Commute S B →
    B ∉ (algebraMap k (Matrix (Fin d) (Fin d) k)).range → Irreducible B.charpoly

theorem kpPrimeMatrixCentralizer : KPPrimeMatrixCentralizer k d := by
  intro hd S B hir hc hn
  let : NeZero d := ⟨hd.ne_zero⟩
  have hint : IsIntegral k B := ⟨B.charpoly, B.charpoly_monic, Matrix.aeval_self_charpoly B⟩
  have hp := (minpoly_prime hir hc).irreducible
  obtain ⟨e, -, he⟩ := BushnellKutzko.charpoly_eq_pow_of_aeval_pow_eq_zero B (minpoly.monic hint)
    hp (e := 1) (by rw [pow_one, minpoly.aeval])
  have hdim := B.charpoly_natDegree_eq_dim
  rw [he, natDegree_pow, Fintype.card_fin] at hdim
  have hdvd : (minpoly k B).natDegree ∣ d := ⟨e, hdim.symm.trans (Nat.mul_comm _ _)⟩
  have hdeg := (hd.eq_one_or_self_of_dvd _ hdvd).resolve_left
    (fun h => hn (minpoly.natDegree_eq_one_iff.mp h))
  rw [hdeg] at hdim
  have he1 : e = 1 := Nat.eq_of_mul_eq_mul_right hd.pos (by simpa using hdim)
  rwa [he, he1, pow_one]

end Langlands.KazhdanPatterson
