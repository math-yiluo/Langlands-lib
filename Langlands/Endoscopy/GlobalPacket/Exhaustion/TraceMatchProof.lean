import Langlands.Endoscopy.GlobalPacket.Exhaustion.TraceMatch
import Langlands.Analysis.OperatorTraceStrongContinuity
import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Analysis.OperatorTraceAdjoint
import Langlands.Analysis.HilbertSchmidtCompactProof
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Finding matching vector states by finite rank compression -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace Topology
open Filter

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v
namespace TraceMatch

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private abbrev ran (X : H →L[ℂ] H) := LinearMap.range X.toLinearMap

private def cut (X C : H →L[ℂ] H) (z : ℂ) :=
  star X * (C * X - z • X)

omit [CompleteSpace H] in
private theorem ran_nontrivial {X : H →L[ℂ] H} (h : X ≠ 0) : Nontrivial (ran X) :=
  Submodule.nontrivial_iff_ne_bot.mpr fun e => h
    (ContinuousLinearMap.coe_injective (LinearMap.range_eq_bot.mp e))

private def onRange (X C : H →L[ℂ] H) (z : ℂ) : ran X →ₗ[ℂ] H :=
  ((star X).toLinearMap.comp (C.toLinearMap - z • LinearMap.id)).comp (ran X).subtype

private theorem cut_range (X C : H →L[ℂ] H) (z : ℂ) :
    ran (cut X C z) ≤ LinearMap.range (onRange X C z) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨X.rangeRestrict v, rfl⟩

private theorem cut_finite {X : H →L[ℂ] H} [FiniteDimensional ℂ (ran X)]
    (C : H →L[ℂ] H) (z : ℂ) : FiniteDimensional ℂ (ran (cut X C z)) :=
  Submodule.finiteDimensional_of_le (cut_range X C z)

private theorem cut_rank {X : H →L[ℂ] H} [FiniteDimensional ℂ (ran X)]
    (h : X ≠ 0) (C : H →L[ℂ] H) :
    ∃ z : ℂ, Module.finrank ℂ (ran (cut X C z)) < Module.finrank ℂ (ran X) := by
  let _ := ran_nontrivial h
  let P := (ran X).orthogonalProjectionOnto
  let T := (P.comp (C.comp (ran X).subtypeL)).toLinearMap
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv, hv0⟩ := hz.exists_hasEigenvector
  have he : P (C v) = z • v := Module.End.mem_eigenspace_iff.mp hv
  have hv' : v ∈ LinearMap.ker (onRange X C z) := by
    apply LinearMap.mem_ker.mpr
    change ContinuousLinearMap.adjoint X (C v - z • (v : H)) = 0
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right, inner_zero_right]
    apply sub_eq_zero.mpr
    change inner ℂ (X.rangeRestrict u : H) (C v) = _
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (X.rangeRestrict u) (C v)]
    change inner ℂ (X.rangeRestrict u) (P (C v)) = _
    rw [he]
    rfl
  have hker : 0 < Module.finrank ℂ (LinearMap.ker (onRange X C z)) := by
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
    intro hzero
    exact hv0 ((Submodule.mem_bot ℂ).mp (hzero ▸ hv'))
  refine ⟨z, lt_of_le_of_lt (Submodule.finrank_mono (cut_range X C z)) ?_⟩
  have hr := LinearMap.finrank_range_add_finrank_ker (onRange X C z)
  omega

omit [CompleteSpace H] in
private theorem unit_in_range {X : H →L[ℂ] H} (h : X ≠ 0) :
    ∃ x ∈ ran X, ‖x‖ = 1 := by
  let _ := ran_nontrivial h
  obtain ⟨x, hx⟩ := exists_ne (0 : ran X)
  let y := (‖x‖ : ℂ)⁻¹ • x
  exact ⟨y, y.property, show ‖y‖ = 1 from norm_smul_inv_norm (𝕜 := ℂ) hx⟩

private theorem cut_zero {X C : H →L[ℂ] H} {z : ℂ} (h : cut X C z = 0)
    {x : H} (hx : x ∈ ran X) (hx1 : ‖x‖ = 1) : inner ℂ x (C x) = z := by
  obtain ⟨v, rfl⟩ := hx
  have e : ContinuousLinearMap.adjoint X (C (X v) - z • X v) = 0 :=
    congrArg (fun a : H →L[ℂ] H => a v) h
  have hi := congrArg (inner ℂ v) e
  change ‖X v‖ = 1 at hx1
  rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hx1, inner_zero_right] at hi
  simpa using sub_eq_zero.mp hi

private abbrev Pair (H : Type u) (K : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  (H →L[ℂ] H) × (K →L[ℂ] K)

private def Weak (A : NonUnitalStarSubalgebra ℂ (Pair H K)) (a : Pair H K) : Prop :=
  ∀ (B : H →L[ℂ] H) (D : K →L[ℂ] K), IsTraceClass B → IsTraceClass D →
    (∀ c ∈ A, operatorTrace (c.1 * B) = operatorTrace (c.2 * D)) →
    operatorTrace (a.1 * B) = operatorTrace (a.2 * D)

variable {A : NonUnitalStarSubalgebra ℂ (Pair H K)} {a b : Pair H K}

private theorem cycle (B C : H →L[ℂ] H) (hB : IsTraceClass B) :
    operatorTrace (C * B) = operatorTrace (B * C) := by
  have h := (operatorTraceCyclicity H H B C (ContinuousLinearMap.id ℂ H) hB).2.2
  exact h

private theorem tc (B C : H →L[ℂ] H) (hB : IsTraceClass B) :
    IsTraceClass (C * B) := isTraceClass_postcomp _ _ hB

private theorem Weak.of_mem (h : a ∈ A) : Weak A a :=
  fun _ _ _ _ hs => hs a h

private theorem Weak.mul (ha : Weak A a) (hb : Weak A b) : Weak A (a * b) := by
  intro B D hB hD hs
  simp only [Prod.fst_mul, Prod.snd_mul, mul_assoc]
  apply ha _ _ (tc B b.1 hB) (tc D b.2 hD)
  intro c hc
  rw [cycle _ _ (tc B b.1 hB), cycle _ _ (tc D b.2 hD),
    mul_assoc, mul_assoc]
  apply hb _ _ (isTraceClass_precomp B c.1 hB) (isTraceClass_precomp D c.2 hD)
  intro d hd
  change operatorTrace (d.1 * (B * c.1)) = operatorTrace (d.2 * (D * c.2))
  rw [← mul_assoc, ← mul_assoc, ← cycle _ _ (tc B d.1 hB),
    ← cycle _ _ (tc D d.2 hD), ← mul_assoc, ← mul_assoc]
  exact hs _ (A.mul_mem hc hd)

private theorem Weak.add (ha : Weak A a) (hb : Weak A b) : Weak A (a + b) := by
  intro B D hB hD hs
  simp only [Prod.fst_add, Prod.snd_add, add_mul]
  rw [operatorTrace_add _ _ (tc B a.1 hB) (tc B b.1 hB),
    operatorTrace_add _ _ (tc D a.2 hD) (tc D b.2 hD)]
  exact congrArg₂ (· + ·) (ha B D hB hD hs) (hb B D hB hD hs)

private theorem Weak.smul (ha : Weak A a) (z : ℂ) : Weak A (z • a) := by
  intro B D hB hD hs
  simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc]
  rw [operatorTrace_smul _ _ (tc B a.1 hB),
    operatorTrace_smul _ _ (tc D a.2 hD)]
  exact congrArg (z * ·) (ha B D hB hD hs)

private theorem conjugate (X Y : H →L[ℂ] H) (hY : IsTraceClass Y) :
    operatorTrace (X * star Y) = star (operatorTrace (star X * Y)) := by
  rw [cycle Y _ hY]
  have he : operatorTrace (star (Y * star X)) = star (operatorTrace (Y * star X)) :=
    operatorTrace_adjoint _ (isTraceClass_precomp Y (star X) hY)
  rwa [star_mul, star_star] at he

private theorem Weak.adj (ha : Weak A a) : Weak A (star a) := by
  intro B D hB hD hs
  have hg := ha (star B) (star D) (isTraceClass_adjoint _ hB) (isTraceClass_adjoint _ hD)
    (fun c hc => by
      rw [conjugate _ _ hB, conjugate _ _ hD]
      exact congrArg star (hs _ (A.star_mem' hc)))
  rw [conjugate _ _ hB, conjugate _ _ hD] at hg
  exact star_injective hg

private theorem finite_trace {X : H →L[ℂ] H} [FiniteDimensional ℂ (ran X)] : IsTraceClass X :=
  (operatorTrace_finite_compression (ran X).subtypeL X.rangeRestrict).1

private theorem square_zero {X : H →L[ℂ] H} (hX : IsTraceClass X)
    (h : operatorTrace (star X * X) = 0) : X = 0 := by
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ H
  have hb := operatorTraceBasis H (star X * X) ι b (isTraceClass_postcomp _ _ hX)
  have he (x : H) : inner ℂ x ((star X * X) x) = ((‖X x‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ x (ContinuousLinearMap.adjoint X (X x)) = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hs : Summable fun i => ‖X (b i)‖ ^ 2 := by
    refine hb.1.congr fun i => ?_
    rw [he, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have ht : ((∑' i, ‖X (b i)‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [← h, hb.2, traceIn, Complex.ofReal_tsum]
    exact tsum_congr fun i => (he (b i)).symm
  have hz := hs.hasSum
  rw [Complex.ofReal_eq_zero.mp ht] at hz
  have hdense : Dense (Submodule.span ℂ (Set.range b) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  refine ContinuousLinearMap.ext_on hdense ?_
  rintro _ ⟨i, rfl⟩
  have hi := congrFun ((hasSum_zero_iff_of_nonneg fun i => sq_nonneg _).mp hz) i
  simpa using hi

private def EqualTraces (A : NonUnitalStarSubalgebra ℂ (Pair H K)) : Prop :=
  ∀ a ∈ A, IsTraceClass a.1 ∧ IsTraceClass a.2 ∧ operatorTrace a.1 = operatorTrace a.2

private theorem Weak.sync_zero (ha : Weak A a) (ht : EqualTraces A)
    [FiniteDimensional ℂ (ran a.1)] [FiniteDimensional ℂ (ran a.2)] : a.1 = 0 ↔ a.2 = 0 := by
  have hf : IsTraceClass a.1 := finite_trace
  have hg : IsTraceClass a.2 := finite_trace
  have h : operatorTrace (star a.1 * a.1) = operatorTrace (star a.2 * a.2) := by
    apply ha.adj _ _ hf hg
    intro c hc
    rw [← cycle _ _ (ht c hc).1, ← cycle _ _ (ht c hc).2.1]
    exact ha _ _ (ht c hc).1 (ht c hc).2.1 fun d hd => (ht _ (A.mul_mem hd hc)).2.2
  constructor
  · intro e
    apply square_zero hg
    rw [← h, e, mul_zero, operatorTrace_zero]
  · intro e
    apply square_zero hf
    rw [h, e, mul_zero, operatorTrace_zero]

private theorem Weak.cut (ha : Weak A a) (hb : b ∈ A) (z : ℂ) :
    Weak A (cut a.1 b.1 z, cut a.2 b.2 z) := by
  have h := ha.adj.mul (((Weak.of_mem hb).mul ha).add (ha.smul (-z)))
  rw [neg_smul, ← sub_eq_add_neg] at h
  exact h

private theorem match_of_finite (ht : EqualTraces A) (ha : Weak A a)
    [FiniteDimensional ℂ (ran a.1)] [FiniteDimensional ℂ (ran a.2)] (hne : a ≠ 0) :
    ∃ (x : H) (y : K), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ∀ c ∈ A, inner ℂ x (c.1 x) = inner ℂ y (c.2 y) := by
  classical
  let P := fun n : ℕ => ∃ b : Pair H K, Weak A b ∧ FiniteDimensional ℂ (ran b.1) ∧
    FiniteDimensional ℂ (ran b.2) ∧ b.1 ≠ 0 ∧ Module.finrank ℂ (ran b.1) = n
  have hp : ∃ n, P n := ⟨_, a, ha, inferInstance, inferInstance,
    fun e => hne (Prod.ext e ((ha.sync_zero ht).mp e)), rfl⟩
  obtain ⟨b, hb, h₁, h₂, hn, hr⟩ := Nat.find_spec hp
  obtain ⟨x, hx, hx1⟩ := unit_in_range hn
  obtain ⟨y, hy, hy1⟩ := unit_in_range (mt (hb.sync_zero ht).mpr hn)
  refine ⟨x, y, hx1, hy1, fun c hc => ?_⟩
  obtain ⟨z, hz⟩ := cut_rank hn c.1
  have hcut := hb.cut hc z
  have hL : FiniteDimensional ℂ (ran (cut b.1 c.1 z)) := cut_finite _ _
  have hR : FiniteDimensional ℂ (ran (cut b.2 c.2 z)) := cut_finite _ _
  have hzero : cut b.1 c.1 z = 0 := by
    by_contra hbad
    rw [hr] at hz
    exact (Nat.find_min hp hz) ⟨_, hcut, hL, hR, hbad, rfl⟩
  exact (cut_zero hzero hx hx1).trans (cut_zero ((hcut.sync_zero ht).mp hzero) hy hy1).symm

private abbrev fixed (T : H →L[ℂ] H) := T.toLinearMap.eqLocus (1 : H →L[ℂ] H).toLinearMap

private def proj (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (fixed T).subtypeL.comp (fixed T).orthogonalProjectionOnto

private theorem compact_of_trace {T : H →L[ℂ] H} (ht : IsTraceClass T) : IsCompactOperator T := by
  obtain ⟨X, Y, hX, _, rfl⟩ := traceClassFactorization H T ht
  exact (hilbertSchmidtCompact H H X hX).comp_clm Y

private theorem proj_finite {T : H →L[ℂ] H} (ht : IsTraceClass T) :
    FiniteDimensional ℂ (ran (proj T)) := by
  have h := ContinuousLinearMap.finite_dimensional_eigenspace (compact_of_trace ht) 1 one_ne_zero
  refine Submodule.finiteDimensional_of_le (S₂ := Module.End.eigenspace T.toLinearMap 1) ?_
  rintro _ ⟨x, rfl⟩
  rw [Module.End.mem_eigenspace_iff, one_smul]
  exact ((fixed T).orthogonalProjectionOnto x).property

private theorem proj_ne_zero {T : H →L[ℂ] H} (ht : IsTraceClass T) (hpos : 0 ≤ T)
    (hn : ‖T‖ = 1) : proj T ≠ 0 := by
  have hne : T ≠ 0 := fun e => by simp [e] at hn
  let _ : Nontrivial (H →L[ℂ] H) := ⟨T, 0, hne⟩
  have hs : (1 : ℂ) ∈ spectrum ℂ T := by
    simpa only [hn, map_one] using spectrum.algebraMap_mem ℂ
      (CStarAlgebra.norm_mem_spectrum_of_nonneg T hpos)
  obtain ⟨x, hx, h0⟩ := ((compact_of_trace ht).hasEigenvalue_iff_mem_spectrum one_ne_zero
    |>.mpr hs).exists_hasEigenvector
  have hm : x ∈ fixed T := by
    rw [Module.End.mem_eigenspace_iff, one_smul] at hx
    exact hx
  have hfix : proj T x = x := congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨x, hm⟩ : fixed T))
  intro e
  exact h0 (hfix.symm.trans (congrArg (fun f : H →L[ℂ] H => f x) e))

private def avg (T : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, T ^ (i + 1)

private theorem avg_tendsto (T : H →L[ℂ] H) (h : ‖T‖ ≤ 1) :
    StronglyTendsTo (avg T) atTop (proj T) := by
  intro x
  have hlim := T.continuous.continuousAt.tendsto.comp
    (T.tendsto_birkhoffAverage_orthogonalProjection h x)
  have e : T (proj T x) = proj T x := ((fixed T).orthogonalProjectionOnto x).property
  rw [← e]
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have hp (i : ℕ) : T^[i] x = (T ^ i) x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
  change T (birkhoffAverage ℂ T id n x) = avg T n x
  simp only [avg, birkhoffAverage, birkhoffSum, id_eq, map_smul, map_sum, hp,
    smul_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']
  rfl

private theorem avg_trace (T : H →L[ℂ] H) (h : ‖T‖ ≤ 1)
    (B : H →L[ℂ] H) (hB : IsTraceClass B) :
    Tendsto (fun n => operatorTrace (avg T n * B)) atTop (𝓝 (operatorTrace (proj T * B))) := by
  have ha := avg_tendsto T h
  obtain ⟨M, hM⟩ := banach_steinhaus (g := avg T) fun x => by
    obtain ⟨m, hm⟩ := (ha x).norm.bddAbove_range
    exact ⟨m, fun n => hm (Set.mem_range_self n)⟩
  exact operatorTrace_comp_tendsto_of_strong B hB ((norm_nonneg _).trans (hM 0))
    (Eventually.of_forall hM) ha

private theorem avg_mem (ha : a ∈ A) (n : ℕ) : (avg a.1 n, avg a.2 n) ∈ A := by
  have hp (i : ℕ) : a ^ (i + 1) ∈ A := by
    induction i with
    | zero => simpa using ha
    | succ i ih => rw [pow_succ]; exact A.mul_mem ih ha
  have hm := A.toSubmodule.smul_mem (n : ℂ)⁻¹
    (A.toSubmodule.sum_mem (t := Finset.range n) (fun i _ => hp i))
  have he : (avg a.1 n, avg a.2 n) = (n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, a ^ (i + 1) := by
    apply Prod.ext <;> simp [avg, Prod.fst_sum, Prod.snd_sum]
  rw [he]
  exact hm

private theorem weak_proj (ha : a ∈ A) (h₁ : ‖a.1‖ ≤ 1) (h₂ : ‖a.2‖ ≤ 1) :
    Weak A (proj a.1, proj a.2) := by
  intro B D hB hD hs
  exact tendsto_nhds_unique_of_eventuallyEq (avg_trace _ h₁ B hB) (avg_trace _ h₂ D hD)
    (Eventually.of_forall fun n => hs _ (avg_mem ha n))

private theorem match_aux (ht : EqualTraces A) (ha : a ∈ A) (hne : a ≠ 0) :
    ∃ (x : H) (y : K), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ∀ c ∈ A, inner ℂ x (c.1 x) = inner ℂ y (c.2 y) := by
  let U := (‖a‖ : ℂ)⁻¹ • a
  have hu : U ∈ A := A.toSubmodule.smul_mem _ ha
  have hun : max ‖U.1‖ ‖U.2‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hne
  let b := star U * U
  have hb : b ∈ A := A.mul_mem (A.star_mem' hu) hu
  have hn : max ‖b.1‖ ‖b.2‖ = 1 := by
    change max ‖star U.1 * U.1‖ ‖star U.2 * U.2‖ = 1
    rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self]
    rcases le_total ‖U.1‖ ‖U.2‖ with h | h
    · rw [max_eq_right h] at hun
      rw [max_eq_right (mul_self_le_mul_self (norm_nonneg _) h), hun, mul_one]
    · rw [max_eq_left h] at hun
      rw [max_eq_left (mul_self_le_mul_self (norm_nonneg _) h), hun, mul_one]
  have h₁ := (ht b hb).1
  have h₂ := (ht b hb).2.1
  have hp₁ := proj_finite h₁
  have hp₂ := proj_finite h₂
  have hw := weak_proj hb ((le_max_left _ _).trans_eq hn) ((le_max_right _ _).trans_eq hn)
  apply match_of_finite ht hw
  intro he
  rcases max_choice ‖b.1‖ ‖b.2‖ with e | e
  · exact proj_ne_zero h₁ (star_mul_self_nonneg U.1) (e.symm.trans hn) (congrArg Prod.fst he)
  · exact proj_ne_zero h₂ (star_mul_self_nonneg U.2) (e.symm.trans hn) (congrArg Prod.snd he)

end TraceMatch

/-- Equal trace characters yield equal vector states on the joint test algebra. -/
theorem traceMatch : TraceMatchStatement.{u,v} := by
  intro H K _ _ _ _ _ _ A ht hne
  obtain ⟨a, ha, h⟩ := hne
  exact TraceMatch.match_aux ht ha h

end Langlands.Endoscopy.GlobalPacket.Exhaustion
