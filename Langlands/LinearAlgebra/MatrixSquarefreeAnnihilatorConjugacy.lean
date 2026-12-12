import Batteries.Tactic.OpenPrivate
import Langlands.LinearAlgebra.MatrixSquarefreeCharpolyConjugacy
import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-! # Matrix conjugacy from a squarefree annihilating polynomial -/

noncomputable section

namespace Langlands

open Polynomial

variable {F : Type*} [Field F]

open private charpoly_eq_prod_of_polynomialModule_equiv from
  Langlands.LinearAlgebra.MatrixSquarefreeCharpolyConjugacy

private def quotientProductEquiv {ι : Type*} [Fintype ι] (q : ι → F[X])
    (hsq : Squarefree (∏ i, q i)) :
    (F[X] ⧸ Ideal.span {∏ i, q i}) ≃ₗ[F[X]] (∀ i, F[X] ⧸ Ideal.span {q i}) := by
  classical
  let I (i : ι) : Ideal F[X] := Ideal.span {q i}
  have hCoprime : Pairwise (fun i j => IsCoprime (I i) (I j)) := by
    intro i j hij
    apply (Ideal.isCoprime_span_singleton_iff _ _).2
    have hdiv : q i * q j ∣ ∏ k, q k := by
      rw [← Finset.prod_pair hij]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    exact (IsRelPrime.of_squarefree_mul (hsq.squarefree_of_dvd hdiv)).isCoprime
  have hI : Ideal.span {∏ i, q i} = ⨅ i, I i := by
    rw [← Ideal.prod_span_singleton,
      Ideal.prod_eq_iInf_of_pairwise_isCoprime
        (s := Finset.univ) (fun i _ j _ hij => hCoprime hij)]
    simp
  let e : (F[X] ⧸ ⨅ i, I i) ≃ₐ[F[X]] (∀ i, F[X] ⧸ I i) :=
    { Ideal.quotientInfRingEquivPiQuotient I hCoprime with
      commutes' := fun _ => rfl }
  exact (Ideal.quotientEquivAlgOfEq F[X] hI).toLinearEquiv.trans e.toLinearEquiv

open UniqueFactorizationMonoid

/-- The product of the polynomial modules attached to the monic irreducible
factors of `q`, indexed with multiplicity. -/
abbrev PolynomialFactorModule [DecidableEq F] (q : F[X]) :=
  (i : normalizedFactors q) → F[X] ⧸ Ideal.span {(i : F[X])}

private def quotientPiEquivOfFactors {ι : Type*} [Fintype ι] [DecidableEq F]
    (p : ι → F[X]) :
    ((i : ι) → F[X] ⧸ Ideal.span {p i}) ≃ₗ[F[X]]
      ((a : (Finset.univ : Finset ι).val.map p) → F[X] ⧸ Ideal.span {(a : F[X])}) := by
  classical
  let M := (Finset.univ : Finset ι).val.map p
  have hcard (a : F[X]) : Fintype.card {i // p i = a} = M.count a := by
    rw [Fintype.card_subtype, Multiset.count_map, ← Finset.filter_val]
    simp only [eq_comm (a := a)]
    rfl
  let fibers : (a : F[X]) → {i // p i = a} ≃ Fin (M.count a) :=
    fun a => (Fintype.equivFin _).trans (finCongr (hcard a))
  let e : ι ≃ M := (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight fibers)
  let Q (a : M) := F[X] ⧸ Ideal.span {(a : F[X])}
  exact LinearEquiv.piCongrLeft F[X] Q e

private theorem nonempty_aevalEquiv_factorModule {n : ℕ} [DecidableEq F]
    (A : Matrix (Fin n) (Fin n) F) {c : F[X]}
    (hc : Squarefree c) (hA : aeval A c = 0) :
    Nonempty (Module.AEval' A.mulVecLin ≃ₗ[F[X]] PolynomialFactorModule A.charpoly) := by
  classical
  have hann : aeval A.mulVecLin c = 0 := by
    let L := Matrix.toLinAlgEquiv' (n := Fin n) (R := F)
    rw [← show L A = A.mulVecLin from rfl, Polynomial.aeval_algHom_apply, hA, map_zero]
  obtain ⟨m, q, -, hq, ⟨e⟩⟩ :=
    polynomialModuleBoundedCyclicDecomposition F (Fin n → F) A.mulVecLin c hc.ne_zero hann
  have hchar := charpoly_eq_prod_of_polynomialModule_equiv A q (fun i => (hq i).1) e
  let factors (i : Fin m) := normalizedFactors (q i)
  have hprod (i : Fin m) : ∏ a : factors i, (a : F[X]) = q i := by
    rw [← Multiset.prod_eq_prod_coe,
      UniqueFactorizationMonoid.prod_normalizedFactors_eq (hq i).1.ne_zero,
      (hq i).1.normalize_eq_self]
  let eqv (i : Fin m) : (F[X] ⧸ Ideal.span {q i}) ≃ₗ[F[X]] PolynomialFactorModule (q i) :=
    (Submodule.quotEquivOfEq _ _ (by rw [hprod i])).trans
      (quotientProductEquiv (fun a : factors i => (a : F[X]))
        (by rw [hprod i]; exact hc.squarefree_of_dvd (hq i).2))
  let ι := Σ i : Fin m, factors i
  let p (x : ι) : F[X] := x.2
  let M := (Finset.univ : Finset ι).val.map p
  have hprodM : M.prod = A.charpoly := by
    rw [Finset.prod_map_val, Fintype.prod_sigma, hchar]
    exact Finset.prod_congr rfl fun i _ => hprod i
  have hfactor (a : F[X]) (ha : a ∈ M) : Irreducible a ∧ a.Monic := by
    obtain ⟨⟨i, b⟩, -, rfl⟩ := Multiset.mem_map.mp ha
    have hb := (Polynomial.mem_normalizedFactors_iff (hq i).1.ne_zero).mp
      (Multiset.coe_mem (x := b))
    exact ⟨hb.1, hb.2.1⟩
  have hM : normalizedFactors A.charpoly = M := by
    rw [← hprodM, UniqueFactorizationMonoid.normalizedFactors_prod_eq M
      (fun a ha => (hfactor a ha).1)]
    calc
      M.map normalize = M.map id := Multiset.map_congr rfl fun a ha =>
        (hfactor a ha).2.normalize_eq_self
      _ = M := Multiset.map_id M
  unfold PolynomialFactorModule
  rw [hM]
  let flatten := (LinearEquiv.piCurry F[X]
    (fun (i : Fin m) (a : factors i) => F[X] ⧸ Ideal.span {(a : F[X])})).symm
  exact ⟨e.trans ((LinearEquiv.piCongrRight eqv).trans
    (flatten.trans (quotientPiEquivOfFactors p)))⟩

/-- For matrices annihilated by a common squarefree polynomial, the
characteristic polynomial determines the conjugacy class. -/
theorem matrixConj_of_squarefree_annihilator_of_charpoly_eq {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) {c : F[X]}
    (hc : Squarefree c) (hA : aeval A c = 0) (hB : aeval B c = 0)
    (hAB : A.charpoly = B.charpoly) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) F,
      (g : Matrix (Fin n) (Fin n) F) * A *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) = B := by
  classical
  obtain ⟨eA⟩ := nonempty_aevalEquiv_factorModule A hc hA
  obtain ⟨eB⟩ := nonempty_aevalEquiv_factorModule B hc hB
  rw [← hAB] at eB
  exact matrixAEvalConjugacy F n A B (eA.trans eB.symm)

end Langlands
