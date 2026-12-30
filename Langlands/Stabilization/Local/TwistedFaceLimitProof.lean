import Langlands.Stabilization.Local.TwistedFaceLimit
import Langlands.Stabilization.Local.TwistedRecursionProof

/-! # Error estimates for the compact recursion before taking the limit -/

noncomputable section
open Filter Topology Classical MeasureTheory Asymptotics
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open GMFamily HarmonicAnalysis Weighted CompactSystem
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M}

private theorem split_estimate (laws : ModifiedDistributionLaws.{w})
    {U : SourceLevi X M} {p : rationalPoints M.G} {A : PointPerturbation.{w} U p}
    {Q : ArthurCorrection A.jordan A.R A.a} (B : FaceControl A Q) :
    A.Converges Q ∧ ∀ f : X.tests.Test, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[A.directions] 1,
      ‖A.modifiedValue Q f -
        modifiedSum A.D A.jordan Q A.C A.measure X.D.ω (splitAt A.D A.jordan Q) f t‖ ≤
        c * B.r t ^ B.s := by
  obtain ⟨h, _, he⟩ := laws A Q B.B B.hω (splitAt A.D A.jordan Q)
    B.heights B.split B.reduced B.compatible B.nonzero B.system B.sums B.multiples
    B.density B.r B.s B.positive B.limit B.nonneg B.estimate
  refine ⟨(he rfl).1, fun f => ?_⟩
  rw [(he rfl).2 f]
  exact (h f).2

namespace FaceSystem
variable (R : FaceSystem.{w} L) (S : CompactSystem (fun g => (G g).tests))
  (u : ∀ g, (G g).tests.Q → (G g).tests.Test) (p : rationalPoints M.G)
  {I : Type z} (l : Filter I) (t : I → R.Parameters p)

omit [CharZero F] in
private theorem approximate_eq (a : R.Parameters p) (g : N) (x : (G g).tests.Q) :
    R.approximate S u p a g x = R.term p a g (u g x) -
      ∑ k ∈ Finset.univ.filter (· < g), R.approximate S u p a k (S.cφ k g (u g x)) := by
  rw [Finset.sum_filter]
  unfold approximate
  rw [WellFounded.fix_eq]
  simp

omit [CharZero F] [PartialOrder N] in
private theorem error_nonneg (a : R.Parameters p) : 0 ≤ R.error p a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [CharZero F] [PartialOrder N] in
private theorem error_limit (ht : ∀ g, Tendsto (fun i => t i g) l
      (𝓝[(R.A p g).directions] 1)) : Tendsto (fun i => R.error p (t i)) l (𝓝 0) := by
  have each (g : N) : Tendsto (fun i => |(R.bounds p g).r (t i g) ^ (R.bounds p g).s|)
      l (𝓝 0) := by
    have h := (R.bounds p g).limit.comp (ht g)
    simpa only [Function.comp_apply, Real.zero_rpow (R.bounds p g).positive.ne', abs_zero]
      using (h.rpow_const (Or.inr (R.bounds p g).positive.le)).abs
  simpa only [error, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun g _ => each g))

private theorem error_row (laws : ModifiedDistributionLaws.{w})
    (h : ∀ p g, (R.A p g).Converges (R.Q p g)) (H : PointLaws (R.family h) S)
    (hu : ∀ g x, (G g).tests.classOf (u g x) = x)
    (ht : ∀ g, Tendsto (fun i => t i g) l (𝓝[(R.A p g).directions] 1))
    (g : N) (x : (G g).tests.Q) :
    (fun i => (R.family h).row S p g x - R.approximate S u p (t i) g x)
      =O[l] (fun i => R.error p (t i)) := by
  have lawsR := twistedRecursion (R.family h) S H
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    have top : (fun i => (R.family h).value p g (u g x) - R.term p (t i) g (u g x))
        =O[l] (fun i => R.error p (t i)) := by
      obtain ⟨c, hc, hb⟩ := (split_estimate laws (R.bounds p g)).2 (u g x)
      refine isBigO_iff.mpr ⟨c, ?_⟩
      filter_upwards [(ht g).eventually hb] with i hi
      refine hi.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
      rw [Real.norm_of_nonneg (R.error_nonneg p _)]
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k =>
        |(R.bounds p k).r (t i k) ^ (R.bounds p k).s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ g))
    let b (k : N) := S.cφ k g (u g x)
    let Δ (k : N) (i : I) :=
      (R.family h).row S p k (b k) - R.approximate S u p (t i) k (b k)
    have low : (∑ k ∈ Finset.univ.filter (· < g), Δ k) =O[l] (fun i => R.error p (t i)) :=
      IsBigO.sum (fun k hk => ih k (Finset.mem_filter.mp hk).2 (b k))
    have hr := (lawsR.2.1 p).1 g (u g x)
    rw [hu, lawsR.1] at hr
    refine (top.sub low).congr_left (fun i => ?_)
    rw [hr, R.approximate_eq, Finset.sum_apply]
    simp only [Δ, b, Finset.sum_sub_distrib]
    abel

end FaceSystem

theorem twistedFaceLimit : TwistedFaceLimitStatement.{w,z} := by
  intro laws F _ _ _ _ _ M N _ _ G L R
  have h := fun p g => (split_estimate laws (R.bounds p g)).1
  refine ⟨h, ?_⟩
  intro S H u hu p I l t ht
  have he := R.error_limit p l t ht
  refine ⟨he, fun g x => ?_⟩
  have hO := R.error_row S u p l t laws h H hu ht g x
  obtain ⟨c, hc, hb⟩ := isBigO_iff'.mp hO
  refine ⟨?_, c, hc, ?_⟩
  · have hh := (tendsto_const_nhds (x := (R.family h).row S p g x)).sub (hO.trans_tendsto he)
    simpa only [sub_sub_cancel, sub_zero] using hh
  · filter_upwards [hb] with i hi
    rwa [Real.norm_of_nonneg (R.error_nonneg p _)] at hi

end Langlands.Stabilization.Local.Twisted
