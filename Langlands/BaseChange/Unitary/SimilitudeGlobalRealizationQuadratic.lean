import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationArithmetic
import Langlands.Global.AdelicFunctoriality.FinitePlaceDegreeTransfer
import Langlands.Global.Arithmetic.SplitFieldGenerator
import Langlands.Global.Arithmetic.SUnitIdelePowerQuotient
import Langlands.Global.Arithmetic.TotallyComplexQuadraticDisjoint

/-!
# Quadratic choices for unitary similitude realization
-/

noncomputable section

open NumberField (InfinitePlace IsTotallyReal IsTotallyComplex)
open Langlands.Global Langlands.Global.AdelicFunctoriality Polynomial
open Langlands.ClassFieldTheory.Global
open scoped BigOperators NumberField AdelicFunctoriality.FiniteExtension

namespace Langlands.BaseChange.Unitary

section SquareClasses

variable {k : Type} [Field k] [NumberField k]

private def finiteSquareClass (v : FinitePlace k) (c : (FiniteCompletion k v)ˣ) :
    Set (FiniteCompletion k v) :=
  Units.val '' {u | u⁻¹ * c ∈ ((powMonoidHom (α := (FiniteCompletion k v)ˣ) 2).range : Set _)}

private theorem isOpen_finiteSquareClass (v : FinitePlace k) (c : (FiniteCompletion k v)ˣ) :
    IsOpen (finiteSquareClass v c) := by
  have ho := Arithmetic.SUnitIdelePowerQuotient.isOpen_finite_powers v 2 (by decide)
  simpa only [finiteSquareClass, ho.interior_eq] using
    (AdelicFunctoriality.isOpen_image_val_inv_mul_mem c
      ((powMonoidHom (α := (FiniteCompletion k v)ˣ) 2).range : Set _))

private theorem mem_finiteSquareClass (v : FinitePlace k) (c : (FiniteCompletion k v)ˣ) :
    (c : FiniteCompletion k v) ∈ finiteSquareClass v c :=
  ⟨c, by
    change c⁻¹ * c ∈ (powMonoidHom (α := (FiniteCompletion k v)ˣ) 2).range
    rw [inv_mul_cancel]
    exact ⟨1, by simp⟩, rfl⟩

private theorem sq_mul_of_mem_finiteSquareClass (v : FinitePlace k)
    {c : (FiniteCompletion k v)ˣ} {x : FiniteCompletion k v}
    (h : x ∈ finiteSquareClass v c) :
    ∃ b : (FiniteCompletion k v)ˣ, x = (b : FiniteCompletion k v) ^ 2 * c := by
  obtain ⟨u, ⟨b, hb⟩, rfl⟩ := h
  change b ^ 2 = u⁻¹ * c at hb
  refine ⟨b⁻¹, ?_⟩
  have hu : u = (b⁻¹) ^ 2 * c := by
    rw [inv_pow, hb, mul_inv_rev, inv_inv, mul_right_comm, inv_mul_cancel, one_mul]
  exact_mod_cast hu

/-- A CM quadratic extension with a radicand in specified finite square classes. -/
theorem exists_cm_quadratic_squareClasses
    (S : Finset (FinitePlace k)) (c : ∀ v : FinitePlace k, (FiniteCompletion k v)ˣ) :
    ∃ (a : k) (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra k M),
      Algebra.IsQuadraticExtension k M ∧ IsTotallyComplex M ∧
      (∃ z : M, z ^ 2 = algebraMap k M a) ∧
      ∀ v ∈ S, ∃ b : (FiniteCompletion k v)ˣ,
        algebraMap k (FiniteCompletion k v) a = (b : FiniteCompletion k v) ^ 2 * c v := by
  let D : IntermediateField k (SeparableClosure k) := ⊥
  obtain ⟨a, ha, M, r, hfin, _, hdeg, hcomplex, _, hr⟩ :=
    exists_totallyComplex_quadratic_disjoint_with_root D S
      (fun v => finiteSquareClass v (c v)) (fun v _ => isOpen_finiteSquareClass v (c v))
      (fun v _ => ⟨_, mem_finiteSquareClass v (c v)⟩)
  let : FiniteDimensional k M := hfin
  exact ⟨a, M, inferInstance, NumberField.of_module_finite k M, inferInstance, ⟨hdeg⟩,
    hcomplex, ⟨r, hr⟩, fun v hv => sq_mul_of_mem_finiteSquareClass v (ha v hv)⟩

end SquareClasses

section SplitQuadratic

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

private theorem splits_X_sq_sub_C_of_sq {K : Type*} [Field K] (x : K) :
    (X ^ 2 - C (x ^ 2) : K[X]).Splits := by
  have h : X ^ 2 - C (x ^ 2) = (X - C x) * (X - C (-x)) := by
    rw [map_neg, map_pow, sub_neg_eq_add, sq_sub_sq, mul_comm]
  rw [h]
  exact (Splits.X_sub_C x).mul (Splits.X_sub_C (-x))

/-- A finite place of a totally real field has two extensions to a totally real
quadratic field with identical completed fields. -/
theorem exists_totallyReal_two_places_above (v : FinitePlace k) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (_ : Algebra k K)
      (w w' : FinitePlacesAbove K v), w ≠ w' ∧
      ∀ q : FinitePlacesAbove K v, ∃ e : FiniteCompletion k v ≃+* FiniteCompletion K q.val,
        Continuous e ∧ Continuous e.symm := by
  classical
  let : Infinite (FinitePlace k) := numberField_finitePlaces_infinite k
  obtain ⟨v', hv'⟩ := Infinite.exists_notMem_finset ({v} : Finset (FinitePlace k))
  have hne : v' ≠ v := by simpa using hv'
  obtain ⟨π, hπ⟩ := exists_unitsExponent_eq_neg_one v'
  let S : Finset (FinitePlace k) := {v, v'}
  let A (q : S) : Set (FiniteCompletion k q.val) :=
    if h : q.val = v' then h.symm ▸ Metric.ball (π : FiniteCompletion k v') ‖(π :
      FiniteCompletion k v')‖ else finiteSquareClass q.val 1
  have hA (q : S) : IsOpen (A q) := by
    rcases q with ⟨q, hq⟩
    by_cases h : q = v'
    · subst q
      simpa only [A, dite_true] using
        (Metric.isOpen_ball (x := (π : FiniteCompletion k v')))
    · simpa only [A, dite_eq_right h] using isOpen_finiteSquareClass q 1
  have hA' (q : S) : (A q).Nonempty := by
    rcases q with ⟨q, hq⟩
    by_cases h : q = v'
    · subst q
      exact ⟨π, by simpa only [A, dite_true] using
        (Metric.mem_ball_self (norm_pos_iff.mpr π.ne_zero))⟩
    · exact ⟨1, by simpa only [A, dite_eq_right h, Units.val_one] using
        mem_finiteSquareClass q 1⟩
  obtain ⟨a, ha, hi⟩ := exists_algebraMap_mem_open S A hA hA'
    (fun w => Metric.ball (1 : w.Completion) 1) (fun _ => Metric.isOpen_ball)
    (fun _ => ⟨_, Metric.mem_ball_self zero_lt_one⟩)
  have hva : Valued.v (algebraMap k (FiniteCompletion k v') a) = WithZero.exp (-1 : ℤ) := by
    rw [valuation_eq_on_uniformizer_ball v' π _ (by
      simpa only [A, dite_true] using ha ⟨v', Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩),
      valued_units, hπ]
  have hns (x : k) : x ^ 2 ≠ a := by
    intro hx
    apply sq_ne_of_odd_valuation v' hva (by decide : Odd (-1 : ℤ))
      (x := algebraMap k (FiniteCompletion k v') x)
    rw [← map_pow, hx]
  have hpos (τ : k →+* ℝ) : 0 < τ a := by
    let w := InfinitePlace.mk (Complex.ofRealHom.comp τ)
    have h := hi w
    simp only [Metric.mem_ball, dist_eq_norm] at h
    rw [← map_one (algebraMap k w.Completion), ← map_sub] at h
    have hw : ‖w.embedding (a - 1)‖ < 1 := by
      rwa [← extensionEmbedding_algebraMap w,
        (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]
    rw [w.norm_embedding_eq] at hw
    change ‖((τ (a - 1) : ℝ) : ℂ)‖ < 1 at hw
    rw [Complex.norm_real, map_sub, map_one, Real.norm_eq_abs, abs_lt] at hw
    linarith [hw.1]
  let p : k[X] := X ^ 2 - C a
  have hp : Irreducible p := X_pow_sub_C_irreducible_of_prime Nat.prime_two hns
  let : Fact (Irreducible p) := ⟨hp⟩
  let K := AdjoinRoot p
  let : FiniteDimensional k K := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let : NumberField K := NumberField.of_module_finite k K
  have hdeg : Module.finrank k K = 2 := by
    rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank]
    exact natDegree_X_pow_sub_C
  have hgen : ∀ x : K, ∃ f : k[X], aeval (AdjoinRoot.root p) f = x := by
    intro x
    obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective x
    exact ⟨f, (AdjoinRoot.aeval_eq f).trans hf⟩
  have hroot : aeval (AdjoinRoot.root p) p = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hr : IsTotallyReal K := totallyReal_of_splitGenerator hgen hroot hp.ne_zero fun τ => by
    have hs := Real.sq_sqrt (hpos τ).le
    simpa only [p, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hs] using
      splits_X_sq_sub_C_of_sq (Real.sqrt (τ a))
  have hsplit : (p.map (algebraMap k (FiniteCompletion k v))).Splits := by
    obtain ⟨b, hb⟩ := sq_mul_of_mem_finiteSquareClass v (c := 1) (x := algebraMap k _ a)
      (by simpa only [A, dite_eq_right hne.symm] using ha ⟨v, Finset.mem_insert_self _ _⟩)
    simpa only [p, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hb, Units.val_one,
      mul_one] using splits_X_sq_sub_C_of_sq (b : FiniteCompletion k v)
  let e (q : FinitePlacesAbove K v) := completionEquivOfSplitGenerator hgen hroot hp.ne_zero
    v q hsplit
  have hcard : Fintype.card (FinitePlacesAbove K v) = 2 := by
    have hs := finiteLocalDegree_sum (L := K) v
    rw [hdeg] at hs
    have hq (q : FinitePlacesAbove K v) :
        Module.finrank (FiniteCompletion k v) (FiniteCompletion K q.val) = 1 :=
      (e q).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self _)
    simpa only [hq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Nat.cast_id] using hs
  obtain ⟨w, w', hww'⟩ := Fintype.one_lt_card_iff.mp (by rw [hcard]; decide)
  refine ⟨K, inferInstance, inferInstance, hr, inferInstance, w, w', hww', fun q => ?_⟩
  let : NontriviallyNormedField (FiniteCompletion k v) :=
    Valued.toNontriviallyNormedField _ (WithZero (Multiplicative ℤ))
  exact ⟨(e q).toRingEquiv, (FiniteExtension.continuous_completionMap v q.val),
    (e q).symm.toLinearMap.continuous_of_finiteDimensional⟩

end SplitQuadratic

end Langlands.BaseChange.Unitary
