import Langlands.Analysis.Local.AdicUnitBall
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! Adic congruences and metric approximations determine the same limits. -/

namespace Langlands.AdicUnitBall

open Filter AdicCompletion
open scoped Topology

universe u v

variable {R : Type u} [CommRing R] {K : Type v} [NormedField K] [CompleteSpace K]
    {I : Ideal R} {c : ℝ} {f : R →+* K}

private lemma approx_exists (hc' : c < 1)
    (hpow : ∀ n : ℕ, ∀ a : R, a ∈ I ^ n ↔ ‖f a‖ ≤ c ^ n)
    (x : AdicCompletion I R) :
    ∃ z : K, ∀ n a, evalₐ I n x = Ideal.Quotient.mk (I ^ n) a → dist z (f a) ≤ c ^ n := by
  obtain ⟨s, rfl⟩ := mk_surjective I R x
  have h (n m : ℕ) (hnm : n ≤ m) : dist (f (s m)) (f (s n)) ≤ c ^ n := by
    rw [dist_eq_norm, ← map_sub, ← hpow, ← Ideal.Quotient.eq]
    exact AdicCompletion.Ideal.mk_eq_mk I hnm s
  have hs : CauchySeq (fun n => f (s n)) := Metric.cauchySeq_iff'.mpr (by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hc'
    exact ⟨n, fun m hm => lt_of_le_of_lt (h n m hm) hn⟩)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨z, fun n a ha => ?_⟩
  rw [evalₐ_mk] at ha
  have hza := hz.dist (tendsto_const_nhds (x := f a))
  apply le_of_tendsto hza
  filter_upwards [eventually_ge_atTop n] with m hm
  change dist (f (s m)) (f a) ≤ c ^ n
  rw [dist_eq_norm, ← map_sub, ← hpow, ← Ideal.Quotient.eq]
  exact (AdicCompletion.Ideal.mk_eq_mk I hm s).trans ha

private lemma divisible_of_congruent (π : R) (hI : I = Ideal.span {π})
    {x : AdicCompletion I R} {n : ℕ} {a : R}
    (ha : evalₐ I n x = Ideal.Quotient.mk (I ^ n) a) :
    algebraMap R (AdicCompletion I R) π ^ n ∣ x - algebraMap R (AdicCompletion I R) a := by
  have hf : I.FG := hI ▸ Submodule.fg_span_singleton _
  have h : evalₐ I n (x - algebraMap R (AdicCompletion I R) a) = 0 := by
    rw [map_sub, ha, sub_eq_zero]
    exact (evalₐ_of I n a).symm
  have hm : x - algebraMap R (AdicCompletion I R) a ∈
      (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
    rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
      pow_smul_top_eq_ker_eval hf, LinearMap.mem_ker,
      ← factor_evalₐ_eq_eval I _ (by simp), h, _root_.map_zero]
  have hi : I ^ n = Ideal.span {π ^ n} := by rw [hI, Ideal.span_singleton_pow]
  rwa [hi, Ideal.map_span, Set.image_singleton, map_pow, Ideal.mem_span_singleton] at hm

/-- Extend a dense map to the closed unit ball using limits of adic representatives. -/
theorem comparison : ComparisonStatement.{u,v} := by
  intro R _ K _ _ _ π f I c hc hc' hpow hdense
  choose g hg using approx_exists hc' hpow
  have hlim : Tendsto (fun n : ℕ => c ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc'
  have rep (x : AdicCompletion I R) (n : ℕ) :
      ∃ a, evalₐ I n x = Ideal.Quotient.mk (I ^ n) a := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    exact ⟨a, ha.symm⟩
  choose r hr using rep
  have tends (x : AdicCompletion I R) (s : ℕ → R)
      (hs : ∀ n, evalₐ I n x = Ideal.Quotient.mk (I ^ n) (s n)) :
      Tendsto (fun n => f (s n)) atTop (𝓝 (g x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).le.trans (hg x n (s n) (hs n))) hlim
  have base (a : R) : g (algebraMap R (AdicCompletion I R) a) = f a :=
    tendsto_nhds_unique (tends _ (fun _ => a) (fun n => evalₐ_of I n a)) tendsto_const_nhds
  have tr (x) := tends x (r x) (hr x)
  let G : AdicCompletion I R →+* K :=
    { toFun := g
      map_zero' := by simpa using base 0
      map_one' := by simpa using base 1
      map_add' := fun x y => by
        apply tendsto_nhds_unique (tends (x + y) (fun n => r x n + r y n) (by
          intro n
          rw [map_add, hr x, hr y, map_add]))
        simpa only [map_add] using (tr x).add (tr y)
      map_mul' := fun x y => by
        apply tendsto_nhds_unique (tends (x * y) (fun n => r x n * r y n) (by
          intro n
          rw [map_mul, hr x, hr y, map_mul]))
        simpa only [map_mul] using (tr x).mul (tr y) }
  refine ⟨G, base, ?_, ?_, ?_⟩
  · intro x y hxy
    change g x = g y at hxy
    apply ext_evalₐ
    intro n
    rw [hr x, hr y, Ideal.Quotient.eq, hpow, map_sub, ← dist_eq_norm]
    apply (IsUltrametricDist.dist_triangle_max _ (g x) _).trans
    rw [dist_comm _ (g x)]
    exact max_le (hg x n _ (hr x n)) (hxy.symm ▸ hg y n _ (hr y n))
  · intro x
    constructor
    · rintro ⟨y, rfl⟩
      have h := hg y 0 0 (by rw [hr y, Ideal.Quotient.eq]; simp)
      simpa [G] using h
    · intro hx
      choose s hs using fun n : ℕ => hdense x hx (c ^ n) (pow_pos hc n)
      let t : AdicCauchySequence I R := ⟨s, by
        intro m n hmn
        rw [SModEq.sub_mem]
        simp only [smul_eq_mul, Ideal.mul_top]
        rw [hpow, map_sub, ← dist_eq_norm]
        apply (IsUltrametricDist.dist_triangle_max _ x _).trans
        rw [dist_comm _ x]
        exact max_le (hs m).le ((hs n).le.trans (pow_le_pow_of_le_one hc.le hc'.le hmn))⟩
      refine ⟨mk I R t, tendsto_nhds_unique (tends _ s (fun n => evalₐ_mk I n t)) ?_⟩
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg)
        (fun n => (dist_comm _ _).le.trans (hs n).le) hlim
  · intro H hbase hb
    apply RingHom.ext
    intro x
    refine tendsto_nhds_unique ?_ (tr x)
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
    obtain ⟨z, hz⟩ := divisible_of_congruent π rfl (hr x n)
    change dist (f (r x n)) (H x) ≤ ‖f π‖ ^ n
    rw [dist_comm, dist_eq_norm, ← hbase, ← map_sub, hz, map_mul, map_pow,
      hbase, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (hb z)

end Langlands.AdicUnitBall
