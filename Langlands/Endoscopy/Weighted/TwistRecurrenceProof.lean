import Langlands.Endoscopy.Weighted.TwistRecurrence
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.GroupScheme.Rational.GeometricPointHom
import Langlands.GroupScheme.MatrixRepresentation.ParabolicOrbitWeightGap
import Langlands.GroupScheme.MatrixRepresentation.TorusCharacterDiagonalization
import Langlands.GroupScheme.MatrixRepresentation.RationalDualConjugateIrreducibility
import Langlands.GroupScheme.Torus.SplitReflection
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect

/-! # Proof of the separable recurrence for a twisted semisimple point

`twistRecurrence` proves `TwistRecurrenceStatement`. A positive power of the twisted
action is conjugation by a point of a split maximal torus over the algebraic closure;
in a weight basis it scales matrix entries by ratios of weights. The recurrence
polynomial is the product of the distinct minimal polynomials of these ratios and of
`1`, with `X ^ d` substituted for `X`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified

universe u

section Polynomials

variable {F : Type*} [Field F]

/-- Substituting `X ^ d` for `X` preserves separability in characteristic zero
when the constant term is nonzero. -/
theorem separable_expand_of_eval_zero_ne [CharZero F] {r : F[X]} (hr : r.Separable)
    (h0 : r.eval 0 ≠ 0) {d : ℕ} (hd : 0 < d) : (expand F d r).Separable := by
  rw [separable_def, derivative_expand]
  refine IsCoprime.mul_right (((separable_def r).mp hr).map (expand F d : F[X] →+* F[X])) ?_
  have hu : IsUnit (d : F[X]) := by
    rw [← map_natCast C]
    exact isUnit_C.mpr (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hd.ne'))
  rw [isCoprime_mul_unit_left_right hu]
  refine IsCoprime.pow_right ?_
  refine (irreducible_X.coprime_iff_not_dvd.mpr ?_).symm
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, expand_eval, zero_pow hd.ne']
  exact h0

variable {K : Type*} [Field K] [Algebra F K]

/-- The product of the distinct minimal polynomials of finitely many nonzero
integral elements is monic, separable, nonzero at zero and kills each element. -/
theorem exists_separable_aeval_eq_zero [CharZero F] [Algebra.IsIntegral F K] (S : Finset K)
    (hS : ∀ z ∈ S, z ≠ 0) :
    ∃ r : F[X], r.Monic ∧ r.Separable ∧ r.eval 0 ≠ 0 ∧ ∀ z ∈ S, aeval z r = 0 := by
  classical
  refine ⟨∏ p ∈ S.image (minpoly F), p, ?_, ?_, ?_, ?_⟩
  · refine monic_prod_of_monic _ _ fun p hp => ?_
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
    exact minpoly.monic (Algebra.IsIntegral.isIntegral z)
  · refine separable_prod' ?_ ?_
    · intro p hp p' hp' hne
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hp'
      refine (minpoly.irreducible (Algebra.IsIntegral.isIntegral z)).coprime_iff_not_dvd.mpr ?_
      intro hdvd
      apply hne
      refine (minpoly.eq_of_irreducible_of_monic
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral w)) ?_
        (minpoly.monic (Algebra.IsIntegral.isIntegral w))).symm
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, map_mul, minpoly.aeval, zero_mul]
    · intro p hp
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
      exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral z)).separable
  · rw [eval_prod, Finset.prod_ne_zero_iff]
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    rw [← coeff_zero_eq_eval_zero]
    exact minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral z) (hS z hz)
  · intro z hz
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ hz) (minpoly.aeval F z)

/-- A linear combination along the coefficients of `expand F d r` only sees the
indices divisible by `d`. -/
theorem sum_expand_smul {V : Type*} [AddCommGroup V] [Module F V] (v : ℕ → V) (r : F[X])
    (d : ℕ) :
    ∑ i ∈ (expand F d r).support, (expand F d r).coeff i • v i =
      ∑ e ∈ r.support, r.coeff e • v (e * d) := by
  let L : F[X] →ₗ[F] V := Polynomial.lsum fun i => (LinearMap.id : F →ₗ[F] F).smulRight (v i)
  have hL (p : F[X]) : L p = ∑ i ∈ p.support, p.coeff i • v i := by
    simp [L, Polynomial.lsum_apply, Polynomial.sum_def]
  rw [← hL]
  conv_lhs => rw [as_sum_support r]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [L, expand_monomial, sum_monomial_index]

end Polynomials

section Matrices

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}

/-- Let `M` be a sequence of matrices over `F` whose images over `K` satisfy
`M (m + 1) = U * M m * U⁻¹`, where `U` is conjugate to the diagonal matrix of
units `lam`. A polynomial vanishing at all ratios `lam a / lam c` gives a linear
recurrence: its coefficients combine the first terms of `M` to zero. -/
theorem sum_smul_eq_zero_of_conj (M : ℕ → Matrix (Fin n) (Fin n) F) (P U : GL (Fin n) K)
    (lam : Fin n → Kˣ)
    (hD : ((P * U * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal fun k => (lam k : K))
    (hM : ∀ m, (M (m + 1)).map (algebraMap F K) =
      (U : Matrix (Fin n) (Fin n) K) * (M m).map (algebraMap F K) *
        ((U⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (r : F[X]) (hr : ∀ a c, aeval ((lam a : K) / lam c) r = 0) :
    ∑ e ∈ r.support, r.coeff e • M e = 0 := by
  let φM := (Algebra.ofId F K).mapMatrix (m := Fin n)
  have hφ (A : Matrix (Fin n) (Fin n) F) : φM A = A.map (algebraMap F K) := rfl
  let N : ℕ → Matrix (Fin n) (Fin n) K := fun m =>
    (P : Matrix (Fin n) (Fin n) K) * φM (M m) * ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hN (m : ℕ) : N (m + 1) * Matrix.diagonal (fun k => (lam k : K)) =
      Matrix.diagonal (fun k => (lam k : K)) * N m := by
    rw [← hD]
    simp only [N, hφ, hM, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  have hNe (m : ℕ) (a c : Fin n) : N m a c = ((lam a : K) / lam c) ^ m * N 0 a c := by
    induction m with
    | zero => rw [pow_zero, one_mul]
    | succ m ih =>
      have h := congrFun (congrFun (hN m) a) c
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      rw [pow_succ, mul_comm (_ ^ m) _, mul_assoc, ← ih, div_mul_eq_mul_div,
        eq_div_iff (Units.ne_zero _)]
      exact h
  have hsum : (P : Matrix (Fin n) (Fin n) K) * φM (∑ e ∈ r.support, r.coeff e • M e) *
      ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 0 := by
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    ext a c
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.zero_apply]
    change ∑ e ∈ r.support, r.coeff e • N e a c = 0
    have h2 (e : ℕ) : r.coeff e • N e a c =
        (algebraMap F K (r.coeff e) * ((lam a : K) / lam c) ^ e) * N 0 a c := by
      rw [hNe e a c, Algebra.smul_def, mul_assoc]
    rw [Finset.sum_congr rfl fun e _ => h2 e, ← Finset.sum_mul]
    have h := hr a c
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def] at h
    rw [h, zero_mul]
  have hzero : φM (∑ e ∈ r.support, r.coeff e • M e) = 0 := by
    have h := congrArg (fun A => ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
      (P : Matrix (Fin n) (Fin n) K)) hsum
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left, mul_zero,
      zero_mul] at h
    exact h
  exact Matrix.map_injective (algebraMap F K).injective (hzero.trans (map_zero φM).symm)

end Matrices

section Geometric

open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Iterating the action of `adjointAt θ s` on rational points gives the action
of `adjointPower θ s`. -/
theorem iterate_mapEquiv_adjointAt (θ : G ≅ G) (s : rationalPoints G) (i : ℕ)
    (g : rationalPoints G) :
    (rationalPoints.mapEquiv (adjointAt θ s))^[i] g =
      rationalPoints.mapEquiv (adjointPower θ s i) g := by
  induction i with
  | zero =>
    change g = g ≫ (𝟙 G : G ⟶ G).hom.hom
    rw [Grp.id_hom_hom, Category.comp_id]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih,
      show adjointPower θ s (i + 1) = adjointPower θ s i ≪≫ adjointAt θ s from
        Function.iterate_succ_apply' _ _ _]
    change (g ≫ _) ≫ _ = g ≫ ((adjointPower θ s i).hom ≫ (adjointAt θ s).hom).hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]

/-- If the geometric base change of `adjointPower θ s d` is conjugation by `t`,
then on the images of rational points it acts by conjugation by `t`. -/
theorem geometricRationalPointHom_mapEquiv_adjointPower {θ : G ≅ G} {s : rationalPoints G}
    {d : ℕ} (t : rationalPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).obj G))
    (ht : (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso (adjointPower θ s d) =
      ((GroupScheme.baseChange (toAlgebraicClosure F)).obj G).innerIso t)
    (y : rationalPoints G) :
    geometricRationalPointHom (K := AlgebraicClosure F) G
        (rationalPoints.mapEquiv (adjointPower θ s d) y) =
      t * geometricRationalPointHom (K := AlgebraicClosure F) G y * t⁻¹ := by
  change baseChangeSectionHom _ G (y ≫ (adjointPower θ s d).hom.hom.hom) = _
  rw [baseChangeSectionHom_naturality, ← Functor.mapIso_hom, ht, comp_innerIso_hom,
    constantPoint_self]
  rfl

end Geometric

open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer in
/-- **MW II.1.5, separable recurrence.** -/
theorem twistRecurrence : TwistRecurrenceStatement.{u} := by
  intro F _ _ G _ _ θ s hG hθ hs n ρ
  classical
  obtain ⟨d, hd, t, ht⟩ := adjointPower.exists_inner hθ s
  obtain ⟨B, T, i, j, hij, e, e', hi, hj⟩ := adjointPower.semisimple hs d
  have ha : (GroupScheme.baseChange (toAlgebraicClosure F)).map
      (adjointAt (adjointPower θ s d) 1).hom =
        (((GroupScheme.baseChange (toAlgebraicClosure F)).obj G).innerIso t).hom := by
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id, ← Functor.mapIso_hom]
    exact congrArg Iso.hom ht
  rw [Functor.mapIso_hom, ha] at hi hj
  obtain ⟨t₀, ht₀⟩ :=
    mem_torus_of_preserves_borelPair hG.baseChange_toAlgebraicClosure hij t e e' hi hj
  have hT : IsSplitTorus T.toGrp :=
    hij.2.1.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  obtain ⟨Q, χ, hχ⟩ := MatrixRepresentation.exists_hasTorusCharacterDiagonal
    (ρ.baseChange (toAlgebraicClosure F)) j hT
  have hD0 := hχ.rationalMatrix_eq_diagonal t₀
  rw [MatrixRepresentation.conjugate_rationalMatrix,
    show rationalPoints.map j t₀ = t from ht₀.symm] at hD0
  generalize (MatrixRepresentation.standard (Fin n)
    (CommRingCat.of (AlgebraicClosure F))).rationalMatrix Q = P at hD0
  -- the iterated twisted action and its effect on matrices over the algebraic closure
  let τ : rationalPoints G → rationalPoints G := rationalPoints.mapEquiv (adjointPower θ s d)
  have hmap (y : rationalPoints G) :
      (ρ.rationalMatrix y : Matrix (Fin n) (Fin n) F).map (algebraMap F (AlgebraicClosure F)) =
        ((ρ.baseChange (toAlgebraicClosure F)).rationalMatrix
          (geometricRationalPointHom (K := AlgebraicClosure F) G y) :
            Matrix (Fin n) (Fin n) (AlgebraicClosure F)) := by
    rw [geometricRationalPointHom_apply,
      MatrixRepresentation.rationalMatrix_baseChange_geometricRationalPoint]
    rfl
  have hstep (y : rationalPoints G) :
      (ρ.rationalMatrix (τ y) : Matrix (Fin n) (Fin n) F).map
          (algebraMap F (AlgebraicClosure F)) =
        ((ρ.baseChange (toAlgebraicClosure F)).rationalMatrix t :
            Matrix (Fin n) (Fin n) (AlgebraicClosure F)) *
          (ρ.rationalMatrix y : Matrix (Fin n) (Fin n) F).map
            (algebraMap F (AlgebraicClosure F)) *
          (((ρ.baseChange (toAlgebraicClosure F)).rationalMatrix t)⁻¹ :
            GL (Fin n) (AlgebraicClosure F)) := by
    rw [hmap, hmap, geometricRationalPointHom_mapEquiv_adjointPower t ht, map_mul, map_mul,
      map_inv, Units.val_mul, Units.val_mul]
  -- the finite set of weight ratios and the polynomial
  let lam : Fin n → (AlgebraicClosure F)ˣ := fun k => rationalCharacterEval (χ k) t₀
  let S : Finset (AlgebraicClosure F) :=
    insert 1 (Finset.univ.image fun ac : Fin n × Fin n => (lam ac.1 : AlgebraicClosure F) / lam ac.2)
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact one_ne_zero
    · obtain ⟨ac, -, rfl⟩ := Finset.mem_image.mp hz
      exact div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  obtain ⟨r, hrm, hrs, hr0, hrS⟩ := exists_separable_aeval_eq_zero (F := F) S hS
  have hr1 : r.eval 1 = 0 := by
    have h := hrS 1 (Finset.mem_insert_self _ _)
    rw [← map_one (algebraMap F (AlgebraicClosure F)),
      aeval_algebraMap_apply_eq_algebraMap_eval] at h
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mp h
  refine ⟨expand F d r, (monic_expand_iff hd).mpr hrm,
    separable_expand_of_eval_zero_ne hrs hr0 hd, ?_, ?_, fun g => ?_⟩
  · rwa [expand_eval, zero_pow hd.ne']
  · rwa [expand_eval, one_pow]
  rw [sum_expand_smul _ r d]
  have hiter (m : ℕ) : (rationalPoints.mapEquiv (adjointAt θ s))^[m * d] g = τ^[m] g := by
    rw [Nat.mul_comm m d, Function.iterate_mul,
      show (⇑(rationalPoints.mapEquiv (adjointAt θ s)))^[d] = τ from
        funext fun y => iterate_mapEquiv_adjointAt θ s d y]
  simp only [hiter]
  let U : GL (Fin n) (AlgebraicClosure F) :=
    (ρ.baseChange (toAlgebraicClosure F)).rationalMatrix t
  let P' : GL (Fin n) (AlgebraicClosure F) := P
  have hD : ((P' * U * P'⁻¹ : GL (Fin n) (AlgebraicClosure F)) :
      Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =
        Matrix.diagonal fun k => (lam k : AlgebraicClosure F) := hD0
  let M : ℕ → Matrix (Fin n) (Fin n) F := fun m => (ρ.rationalMatrix (τ^[m] g) : _)
  have hM (m : ℕ) : (M (m + 1)).map (algebraMap F (AlgebraicClosure F)) =
      (U : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) *
        (M m).map (algebraMap F (AlgebraicClosure F)) *
          ((U⁻¹ : GL (Fin n) (AlgebraicClosure F)) :
            Matrix (Fin n) (Fin n) (AlgebraicClosure F)) := by
    simp only [M, Function.iterate_succ_apply']
    exact hstep _
  have hr (a c : Fin n) : aeval ((lam a : AlgebraicClosure F) / lam c) r = 0 := by
    have hmem : (lam a : AlgebraicClosure F) / lam c ∈ S :=
      Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨(a, c), Finset.mem_univ _, rfl⟩))
    exact hrS _ hmem
  exact sum_smul_eq_zero_of_conj M P' U lam hD hM r hr

end Langlands.Endoscopy.Weighted.Unramified
