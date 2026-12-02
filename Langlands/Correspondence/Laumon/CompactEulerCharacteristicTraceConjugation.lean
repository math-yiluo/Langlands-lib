import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.ZetaFunction.TraceFormula
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Comparison of compact-support Euler characteristics by conjugation of traces

The trace formula identifies positive Frobenius power traces with sums of local traces.
Invertibility of Frobenius supplies a linear relation expressing the trace at power zero
in terms of positive powers. The relation descends along a field embedding by a linear
retraction, so conjugation of the local traces preserves the alternating dimension sum.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The nonnegative powers of a unit in a finite algebra each lie in the span of a fixed
finite list of strictly later powers. Use a monic polynomial for the inverse of the unit. -/
private theorem exists_unit_power_relation {E R : Type*} [Field E] [Ring R]
    [Algebra E R] [Module.Finite E R] (x : Rˣ) :
    ∃ (d : ℕ) (c : ℕ → E), ∀ n : ℕ,
      (x : R) ^ n = ∑ i ∈ Finset.range d, c i • (x : R) ^ (n + (d - i)) := by
  obtain ⟨p, hp, hroot⟩ := IsIntegral.of_finite E (↑(x⁻¹) : R)
  classical
  have hcancel (i : ℕ) (hi : i ≤ p.natDegree) :
      (↑(x⁻¹) : R) ^ i * (x : R) ^ p.natDegree = (x : R) ^ (p.natDegree - i) := by
    have hi' : (↑(x⁻¹) : R) ^ i * (x : R) ^ i = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
        inv_mul_cancel]
      rfl
    calc
      _ = ((↑(x⁻¹) : R) ^ i * (x : R) ^ i) * (x : R) ^ (p.natDegree - i) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
      _ = _ := by rw [hi', one_mul]
  change Polynomial.aeval (↑(x⁻¹) : R) p = 0 at hroot
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul] at hroot
  have heval := congrArg (· * (x : R) ^ p.natDegree) hroot
  simp only [add_mul, Finset.sum_mul, smul_mul_assoc, zero_mul] at heval
  have heval' : (∑ i ∈ Finset.range p.natDegree,
      p.coeff i • (x : R) ^ (p.natDegree - i)) + 1 = 0 := by
    rw [hcancel _ le_rfl, Nat.sub_self, pow_zero] at heval
    refine (congrArg (· + (1 : R)) (Finset.sum_congr rfl fun i hi ↦ ?_)).trans heval
    rw [hcancel _ (Finset.mem_range.mp hi).le]
  have hone : (1 : R) = ∑ i ∈ Finset.range p.natDegree,
      (-p.coeff i) • (x : R) ^ (p.natDegree - i) := by
    simp only [neg_smul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right heval'
  refine ⟨p.natDegree, fun i ↦ -p.coeff i, fun n ↦ ?_⟩
  calc
    (x : R) ^ n = (x : R) ^ n * 1 := (mul_one _).symm
    _ = _ := by rw [hone, Finset.mul_sum]; simp only [mul_smul_comm, ← pow_add]

/-- A power relation descends to the field of definition of the evaluations, by projecting
its coefficients along a linear retraction of the field embedding. -/
private theorem exists_power_evaluation_relation {K E R : Type*} [Field K] [Field E] [Ring R]
    [Algebra E R] [Module.Finite E R] (ι : K →+* E) (x : Rˣ) (tr : R →ₗ[E] E)
    (s : ℕ → K) (hs : ∀ n, tr ((x : R) ^ n) = ι (s n)) :
    ∃ (d : ℕ) (c : ℕ → K), ∀ n : ℕ,
      s n = ∑ i ∈ Finset.range d, c i * s (n + (d - i)) := by
  let : Algebra K E := ι.toAlgebra
  obtain ⟨r, hr⟩ := (Algebra.linearMap K E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  have hr' (a : K) : r (ι a) = a := LinearMap.congr_fun hr a
  obtain ⟨d, a, ha⟩ := exists_unit_power_relation (E := E) x
  refine ⟨d, fun i ↦ r (a i), fun n ↦ ?_⟩
  have h := congrArg tr (ha n)
  simp only [map_sum, map_smul, hs] at h
  have h' := congrArg r h
  simp only [hr', map_sum] at h'
  refine h'.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smul_eq_mul, mul_comm (a i)]
  change r (algebraMap K E (s (n + (d - i))) * a i) = _
  rw [← Algebra.smul_def (R := K), map_smul, smul_eq_mul, mul_comm]

/-- Sequences obtained by evaluating powers of units in finite algebras can be compared over
any common coefficient field. Agreement at positive powers implies agreement at zero. -/
private theorem power_evaluation_zero_eq {K E R S : Type*} [Field K] [Field E] [Ring R] [Ring S]
    [Algebra E R] [Algebra E S] [Module.Finite E R] [Module.Finite E S]
    (ι κ : K →+* E) (x : Rˣ) (y : Sˣ) (tr : R →ₗ[E] E) (tr' : S →ₗ[E] E)
    (s t : ℕ → K) (hs : ∀ n, tr ((x : R) ^ n) = ι (s n))
    (ht : ∀ n, tr' ((y : S) ^ n) = κ (t n)) (hst : ∀ n > 0, s n = t n) :
    s 0 = t 0 := by
  obtain ⟨d, a, ha⟩ := exists_power_evaluation_relation ι x tr s hs
  obtain ⟨e, b, hb⟩ := exists_power_evaluation_relation κ y tr' t ht
  calc
    s 0 = ∑ i ∈ Finset.range d, a i * t (d - i) := by
      rw [ha 0]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Nat.zero_add, hst _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))]
    _ = ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range e, a i * (b j * t (d - i + (e - j))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb (d - i), Finset.mul_sum]
    _ = ∑ j ∈ Finset.range e, ∑ i ∈ Finset.range d, b j * (a i * s (e - j + (d - i))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_left_comm, Nat.add_comm (d - i), hst]
      exact Nat.add_pos_right _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))
    _ = t 0 := by
      rw [hb 0]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.mul_sum, ← ha (e - j), Nat.zero_add,
        hst _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hj))]

section Frobenius

variable {E : Type*} [Field E] (V : ℤ → FrobeniusModule.{w} E) (S : Finset ℤ)

private abbrev FrobeniusEndFamily := (i : S) → Module.End E (V i).carrier

private def frobeniusUnitFamily : (FrobeniusEndFamily V S)ˣ where
  val i := (V i).frobeniusEnd
  inv i := (V i).frobenius.symm.toLinearMap
  val_inv := funext fun i ↦
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (V i).frobenius).val_inv
  inv_val := funext fun i ↦
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (V i).frobenius).inv_val

private def alternatingTraceFamily : FrobeniusEndFamily V S →ₗ[E] E :=
  ∑ i : S, ((i : ℤ).negOnePow : ℤ) •
    (LinearMap.trace E (V i).carrier).comp (LinearMap.proj i)

private theorem alternatingTraceFamily_apply_pow (n : ℕ) :
    alternatingTraceFamily V S ((↑(frobeniusUnitFamily V S) : FrobeniusEndFamily V S) ^ n) =
      ∑ i ∈ S, (i.negOnePow : ℤ) • LinearMap.trace E (V i).carrier
        ((V i).frobeniusEnd ^ n) := by
  simp only [alternatingTraceFamily, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.pow_apply, frobeniusUnitFamily]
  exact Finset.sum_coe_sort S (fun i : ℤ ↦
    (i.negOnePow : ℤ) • LinearMap.trace E (V i).carrier ((V i).frobeniusEnd ^ n))

private theorem finrank_sum_eq_of_trace_pow_embeddings {K : Type*} [Field K] [CharZero K]
    (ι κ : K →+* E) (W : ℤ → FrobeniusModule.{w} E) (T : Finset ℤ) (f : ℕ → K)
    (hV : ∀ n > 0, (∑ i ∈ S, (i.negOnePow : ℤ) • LinearMap.trace E (V i).carrier
      ((V i).frobeniusEnd ^ n)) = ι (f n))
    (hW : ∀ n > 0, (∑ i ∈ T, (i.negOnePow : ℤ) • LinearMap.trace E (W i).carrier
      ((W i).frobeniusEnd ^ n)) = κ (f n)) :
    ∑ i ∈ S, (i.negOnePow : ℤ) * (Module.finrank E (V i).carrier : ℤ) =
      ∑ i ∈ T, (i.negOnePow : ℤ) * (Module.finrank E (W i).carrier : ℤ) := by
  let e (D : ℤ → FrobeniusModule.{w} E) (U : Finset ℤ) : ℤ :=
    ∑ i ∈ U, (i.negOnePow : ℤ) * (Module.finrank E (D i).carrier : ℤ)
  let s (D : ℤ → FrobeniusModule.{w} E) (U : Finset ℤ) (n : ℕ) : K :=
    if n = 0 then (e D U : K) else f n
  have heval (D : ℤ → FrobeniusModule.{w} E) (U : Finset ℤ) (j : K →+* E)
      (hD : ∀ n > 0, (∑ i ∈ U, (i.negOnePow : ℤ) • LinearMap.trace E (D i).carrier
        ((D i).frobeniusEnd ^ n)) = j (f n)) (n : ℕ) :
      alternatingTraceFamily D U
        ((↑(frobeniusUnitFamily D U) : FrobeniusEndFamily D U) ^ n) = j (s D U n) := by
    rw [alternatingTraceFamily_apply_pow]
    by_cases hn : n = 0
    · subst n
      simp [s, e, zsmul_eq_mul, LinearMap.trace_one]
    · simpa only [s, ite_eq_right hn] using hD n (Nat.pos_of_ne_zero hn)
  have h := power_evaluation_zero_eq ι κ
    (frobeniusUnitFamily V S) (frobeniusUnitFamily W T)
    (alternatingTraceFamily V S) (alternatingTraceFamily W T)
    (s V S) (s W T) (heval V S ι hV) (heval W T κ hW)
    (fun n hn ↦ by simp [s, hn.ne'])
  have he : (e V S : K) = (e W T : K) := by
    simpa only [s, ite_eq_left rfl] using h
  exact Int.cast_injective he

end Frobenius

set_option synthInstance.maxHeartbeats 400000 in
/-- On a separated scheme of finite type over a finite field, two bounded constructible
complexes have equal compact-support Euler characteristics if their local trace functions
on all finite extensions of the base field come from a common family of elements by two
embeddings of a field of characteristic zero into `ℚ̄_ℓ`. -/
def CompactEulerCharacteristicTraceConjugationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom],
      let _ : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      ∀ (A : Type v) [Field A] [CharZero A] (ι κ : A →+* PadicAlgCl ℓ)
        (F G : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
        (t : (n : ℕ) →
          (X.left ↘ Spec (.of k)).fieldPoints (FiniteField.galoisExtension k n) → A),
        (∀ n > 0, ∀ x, ((weilRealization k ℓ X).obj F).traceFunction n x = ι (t n x) ∧
          ((weilRealization k ℓ X).obj G).traceFunction n x = κ (t n x)) →
        compactEulerCharacteristic k ℓ X F = compactEulerCharacteristic k ℓ X G

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Positive Frobenius power traces are the sums of local traces by the trace formula.
Comparing the power-zero terms gives the desired Euler characteristic equality. -/
theorem compactEulerCharacteristicTraceConjugation :
    CompactEulerCharacteristicTraceConjugationStatement.{u, v} := by
  intro k _ _ ℓ _ _ X _ _ _ _
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  have : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  have : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  intro A _ _ ι κ F G t ht
  classical
  let f (n : ℕ) := ∑ᶠ x, t n x
  have traceData (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (j : A →+* PadicAlgCl ℓ)
      (hM : ∀ n > 0, ∀ x, ((weilRealization k ℓ X).obj M).traceFunction n x = j (t n x)) :
      ∃ (S : Finset ℤ),
        compactEulerCharacteristic k ℓ X M =
          (∑ i ∈ S, (i.negOnePow : ℤ) * (compactCohomologyDimension k ℓ X M i : ℤ)) ∧
        ∀ n > 0, (∑ i ∈ S, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
          ((((weilRealization k ℓ X).obj M).compactlySupportedCohomology i).frobeniusEnd ^ n)) =
            j (f n) := by
    let M' := (weilRealization k ℓ X).obj M
    obtain ⟨a, b, hab⟩ := M'.exists_subsingleton_compactlySupportedCohomology
    let S := Finset.Icc a b
    have hS (i : ℤ) (hi : i ∉ S) :
        Subsingleton (M'.compactlySupportedCohomology i).carrier := by
      apply hab
      simp only [S, Finset.mem_Icc] at hi
      omega
    refine ⟨S, ?_, fun n hn ↦ ?_⟩
    · unfold compactEulerCharacteristic
      apply finsum_eq_sum_of_support_subset
      intro i hi
      by_contra h
      have := hS i h
      exact hi (by simp [compactCohomologyDimension, M', Module.finrank_zero_of_subsingleton])
    · have htr := M'.finsum_trace_compactlySupportedCohomology_eq hn
      rw [finsum_eq_sum_of_support_subset _ (s := S) (by
        intro i hi
        by_contra h
        have := hS i h
        exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero]))] at htr
      refine htr.trans ?_
      change _ = j.toAddMonoidHom (∑ᶠ x, t n x)
      rw [j.toAddMonoidHom.map_finsum_of_injective j.injective]
      exact finsum_congr (fun x ↦ hM n hn x)
  obtain ⟨S, hF, hF'⟩ := traceData F ι (fun n hn x ↦ (ht n hn x).1)
  obtain ⟨T, hG, hG'⟩ := traceData G κ (fun n hn x ↦ (ht n hn x).2)
  rw [hF, hG]
  exact finrank_sum_eq_of_trace_pow_embeddings
    (fun i ↦ ((weilRealization k ℓ X).obj F).compactlySupportedCohomology i) S ι κ
    (fun i ↦ ((weilRealization k ℓ X).obj G).compactlySupportedCohomology i) T f hF' hG'

end Langlands.Henniart.Laumon
