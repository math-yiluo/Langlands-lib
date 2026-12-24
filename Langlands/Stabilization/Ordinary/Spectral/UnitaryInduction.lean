import Langlands.Stabilization.Ordinary.Spectral.UnitaryTuple
import Langlands.Stabilization.Ordinary.Spectral.InvariantEstimate

/-! The common fixed-level recursion for the two differences of spectral distributions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Classical NNReal
open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Diagram

universe w u v z a
variable {F : Type} [Field F] [NumberField F] {ι : Type z} (A : Diagram.{w,u,v,z} F ι)

/-- A family on the tests of the diagram, indexed by nonnegative radius. -/
structure Series where
  ordinary : ∀ i, ℝ≥0 → A.Form i

/-- Ordinary invariant, unitary and discrete series at the chosen levels. -/
def invariantSeries : A.Series := ⟨fun i t => (A.site i).formulas.atRadius t⟩

abbrev Tuples := ∀ i (t : ℝ≥0), UnitaryTuple.{w,u,v,a} (A.site i).formulas t

def unitarySeries (U : A.Tuples) : A.Series := ⟨fun i t => (U i t).unitary⟩

def Estimates : Prop := ∀ i (t : ℝ≥0) f, (A.site i).level.Estimated t f

def discreteSeries (h : A.Estimates) : A.Series :=
  ⟨fun i t => discreteAtLinear _ (A.site i).level t (h i t)⟩

namespace Series

variable {A} (B C : A.Series)

/-- The recursion uses the same representative for all series. -/
def residual : ∀ i, ℝ≥0 → A.Form i :=
  (measure A.rank).wf.fix (C := fun i => ℝ≥0 → A.Form i) fun i rec t =>
    B.ordinary i t - ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c •
      (rec (A.next i c) (A.decrease i c) (t + (A.link i c).shift)).comp
        (A.link i c).representative

def stable (i : ι) (_ : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ≥0) : A.Form i :=
  B.residual i t

def proper (i : ι) (t : ℝ≥0) : A.Form i :=
  ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c •
    (B.stable (A.next i c) (A.link i c).target_quasi (t + (A.link i c).shift)).comp
      (A.link i c).representative

def endoscopic (i : ι) (t : ℝ≥0) : A.Form i :=
  B.proper i t + if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then B.residual i t else 0

theorem residual_eq (i : ι) (t : ℝ≥0) :
    B.residual i t = B.ordinary i t - B.proper i t := by
  rw [residual, WellFounded.fix_eq]
  rfl

theorem proper_apply (i : ι) (t : ℝ≥0) (x : (A.site i).Test) :
    B.proper i t x = ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c *
      B.residual (A.next i c) (t + (A.link i c).shift) ((A.link i c).representative x) := by
  simp only [proper, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem endoscopic_quasi (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ≥0) : B.endoscopic i t = B.ordinary i t := by
  rw [endoscopic, ite_eq_left hq, B.residual_eq, add_sub_cancel]

theorem endoscopic_other (i : ι) (hq : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ≥0) : B.endoscopic i t = B.proper i t := by
  rw [endoscopic, ite_eq_right hq, add_zero]

/-- Vanishing on the stable orbital kernel at each immediate target. -/
def LowerNull (i : ι) (t : ℝ≥0) : Prop :=
  ∀ c, (A.site (A.next i c)).model.unstable ≤
    LinearMap.ker (B.residual (A.next i c) (t + (A.link i c).shift))

theorem proper_match (i : ι) (t : ℝ≥0) (x : (A.site i).Test)
    (R : ∀ c, (A.link i c).Rows) (h : B.LowerNull i t)
    (y : ∀ c, (A.site (A.next i c)).Test) (hy : ∀ c, (A.link i c).Matches x (y c)) :
    B.proper i t x = ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c *
      B.stable (A.next i c) (A.link i c).target_quasi (t + (A.link i c).shift) (y c) := by
  rw [B.proper_apply]
  exact Finset.sum_congr rfl fun c _ => congrArg ((A.site i).weight c * ·)
    ((hy c).apply (R c) (h c))

def difference : A.Series := ⟨fun i t => B.ordinary i t - C.ordinary i t⟩

theorem residual_difference (i : ι) (t : ℝ≥0) :
    (B.difference C).residual i t = B.residual i t - C.residual i t := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    rw [(B.difference C).residual_eq, B.residual_eq, C.residual_eq, sub_sub_sub_comm]
    congr 1
    ext x
    rw [LinearMap.sub_apply, proper_apply, proper_apply, proper_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih (A.next i c) (A.decrease i c), LinearMap.sub_apply, mul_sub]

theorem lowerNull_difference {i : ι} {t : ℝ≥0} (h : B.LowerNull i t) (h' : C.LowerNull i t) :
    (B.difference C).LowerNull i t := by
  intro c x hx
  rw [LinearMap.mem_ker, residual_difference, LinearMap.sub_apply,
    LinearMap.mem_ker.mp (h c hx), LinearMap.mem_ker.mp (h' c hx), sub_zero]

theorem proper_difference (i : ι) (t : ℝ≥0) :
    (B.difference C).proper i t = B.proper i t - C.proper i t := by
  ext x
  rw [LinearMap.sub_apply, proper_apply, proper_apply, proper_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [residual_difference, LinearMap.sub_apply, mul_sub]

theorem endoscopic_difference (i : ι) (t : ℝ≥0) :
    (B.difference C).endoscopic i t = B.endoscopic i t - C.endoscopic i t := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · simp only [endoscopic_quasi _ i hq]
    rfl
  · simp only [endoscopic_other _ i hq, proper_difference]

/-- Simultaneous endoscopic and stable expansion reduces to the proper sum
and the ordinary expansion at a quasisplit source. -/
theorem expansion_iff (i : ι) (t : ℝ≥0) (x : (A.site i).Test) (e s : ℂ) :
    (B.endoscopic i t x = e ∧ ∀ hq, B.stable i hq t x = s) ↔
      (B.proper i t x = e - (if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then s else 0) ∧
      ((A.site i).S.G.toMultipleGroup.IsQuasiSplit → B.ordinary i t x = e)) := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · simp only [B.endoscopic_quasi i hq, stable, B.residual_eq, LinearMap.sub_apply,
      hq, forall_const, ite_true]
    exact ⟨fun ⟨he, hs⟩ => ⟨by rw [← he, ← hs, sub_sub_cancel], he⟩,
      fun ⟨hp, he⟩ => ⟨he, by rw [hp, he, sub_sub_cancel]⟩⟩
  · simp [B.endoscopic_other i hq, hq]

end Series

theorem invariantSeries_residual (i : ι) (t : ℝ≥0) :
    A.invariantSeries.residual i t = A.residual i (some t) := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    rw [Series.residual_eq, A.residual_eq]
    congr 1
    ext x
    rw [Series.proper_apply, A.proper_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih (A.next i c) (A.decrease i c)]
    rfl

theorem invariantSeries_endoscopic (i : ι) (t : ℝ≥0) :
    A.invariantSeries.endoscopic i t = A.endoscopic i (some t) := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [Series.endoscopic_quasi _ i hq, A.endoscopic_quasi i hq]
    rfl
  · rw [Series.endoscopic_other _ i hq, A.endoscopic_other i hq]
    ext x
    rw [Series.proper_apply, A.proper_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [A.invariantSeries_residual]
    rfl

/-- The endoscopic difference less its quasisplit contribution on matching tests. -/
theorem Series.difference_match {A : Diagram.{w,u,v,z} F ι} (B C : A.Series)
    (i : ι) (t : ℝ≥0) (x : (A.site i).Test)
    (R : ∀ c, (A.link i c).Rows) (h : (B.difference C).LowerNull i t)
    (y : ∀ c, (A.site (A.next i c)).Test) (hy : ∀ c, (A.link i c).Matches x (y c)) :
    (B.endoscopic i t x - C.endoscopic i t x) -
      (if hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit then
        B.stable i hq t x - C.stable i hq t x else 0) =
      ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c *
        (B.stable (A.next i c) (A.link i c).target_quasi (t + (A.link i c).shift) (y c) -
         C.stable (A.next i c) (A.link i c).target_quasi (t + (A.link i c).shift) (y c)) := by
  have hp := (B.difference C).proper_match i t x R h y hy
  simp only [Series.stable, Series.residual_difference, LinearMap.sub_apply] at hp
  refine Eq.trans ?_ hp
  rw [← LinearMap.sub_apply, ← Series.endoscopic_difference, Series.endoscopic,
    LinearMap.add_apply]
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [dite_eq_left hq, ite_eq_left hq, Series.residual_difference, LinearMap.sub_apply]
    exact add_sub_cancel_right _ _
  · rw [dite_eq_right hq, ite_eq_right hq, LinearMap.zero_apply, add_zero, sub_zero]

/-- Reduction of the two expansion identities in (10.16)–(10.17). -/
theorem weighted_iff (U : A.Tuples) (i : ι) (t : ℝ≥0) (x : (A.site i).Test) (e s : ℂ) :
    (A.endoscopic i (some t) x - (A.unitarySeries U).endoscopic i t x = e ∧
      ∀ hq, A.stable i hq (some t) x - (A.unitarySeries U).stable i hq t x = s) ↔
    ((A.invariantSeries.difference (A.unitarySeries U)).proper i t x =
      e - (if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then s else 0) ∧
      ((A.site i).S.G.toMultipleGroup.IsQuasiSplit → (U i t).weighted x = e)) := by
  have h := (A.invariantSeries.difference (A.unitarySeries U)).expansion_iff i t x e s
  have ho : (A.invariantSeries.difference (A.unitarySeries U)).ordinary i t x =
      (U i t).weighted x := (U i t).weighted_eq x
  rw [ho] at h
  simp only [Series.endoscopic_difference, Series.stable, Series.residual_difference,
    LinearMap.sub_apply, A.invariantSeries_residual, A.invariantSeries_endoscopic] at h
  exact h

/-- Fixed-level reduction for the difference of unitary and discrete terms. -/
theorem induced_iff (U : A.Tuples) (h : A.Estimates) (i : ι) (t : ℝ≥0) (x : (A.site i).Test)
    (htr : (U i t).TraceAt x) (e s : ℂ) :
    ((A.unitarySeries U).endoscopic i t x - (A.discreteSeries h).endoscopic i t x = e ∧
      ∀ hq, (A.unitarySeries U).stable i hq t x - (A.discreteSeries h).stable i hq t x = s) ↔
    (((A.unitarySeries U).difference (A.discreteSeries h)).proper i t x =
      e - (if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then s else 0) ∧
      ((A.site i).S.G.toMultipleGroup.IsQuasiSplit → (U i t).induced x = e)) := by
  have hd := ((A.unitarySeries U).difference (A.discreteSeries h)).expansion_iff i t x e s
  have ho : ((A.unitarySeries U).difference (A.discreteSeries h)).ordinary i t x =
      (U i t).induced x := (U i t).induced_eq x (h i t x) htr
  rw [ho] at hd
  simp only [Series.endoscopic_difference, Series.stable, Series.residual_difference,
    LinearMap.sub_apply] at hd
  exact hd

end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Diagram
