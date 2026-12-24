import Langlands.Stabilization.Ordinary.Spectral.InvariantTransfer

/-! Recursive endoscopic and quasisplit forms at a common level. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open scoped Classical NNReal
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction

universe w u v z
variable {F : Type} [Field F] [NumberField F]

/-- Every outgoing link corresponds to a proper class at the source level. -/
structure Diagram (F : Type) [Field F] [NumberField F] (ι : Type z) where
  site : ι → Site.{w,u,v} F
  next : ∀ i, (site i).Proper → ι
  link : ∀ i c, Link (site i) c (site (next i c))
  dimensions : DiscreteInduction.DimensionBounds F
  finite : EllipticFinitenessStatement

namespace Diagram

variable {ι : Type z} (A : Diagram.{w,u,v,z} F ι)

def rank (i : ι) := Descent.inductionRank (A.site i).S.G

theorem decrease (i : ι) (c : (A.site i).Proper) : A.rank (A.next i c) < A.rank i :=
  (A.link i c).decrease A.dimensions

abbrev Form (i : ι) := (A.site i).Test →ₗ[ℂ] ℂ

/-- `none` denotes the full distribution, `some t` the radius component. -/
def ordinary (i : ι) : Option ℝ → A.Form i
  | none => (A.site i).formulas.full
  | some t => (A.site i).formulas.atRadius t

def move (i : ι) (c : (A.site i).Proper) (r : Option ℝ) : Option ℝ :=
  r.map (· + ((A.link i c).shift : ℝ))

/-- Subtract the contributions of all proper classes, each evaluated on
the auxiliary group at the translated radius. -/
def residual : ∀ i, Option ℝ → A.Form i :=
  (measure A.rank).wf.fix (C := fun i => Option ℝ → A.Form i) fun i rec r =>
    A.ordinary i r - ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c •
      (rec (A.next i c) (A.decrease i c) (A.move i c r)).comp (A.link i c).representative

def stable (i : ι) (_ : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (r : Option ℝ) :
    A.Form i := A.residual i r

def transferred (i : ι) (c : (A.site i).Proper) (r : Option ℝ) : A.Form i :=
  (A.stable (A.next i c) (A.link i c).target_quasi (A.move i c r)).comp
    (A.link i c).representative

def proper (i : ι) (r : Option ℝ) : A.Form i :=
  ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c • A.transferred i c r

theorem residual_eq (i : ι) (r : Option ℝ) :
    A.residual i r = A.ordinary i r - A.proper i r := by
  rw [residual, WellFounded.fix_eq]
  rfl

theorem proper_apply (i : ι) (r : Option ℝ) (x : (A.site i).Test) :
    A.proper i r x = ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c *
      A.residual (A.next i c) (A.move i c r) ((A.link i c).representative x) := by
  simp only [proper, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- Equation (10.14), with the same convention for the full distribution. -/
def endoscopic (i : ι) (r : Option ℝ) : A.Form i :=
  A.proper i r + if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then A.residual i r else 0

theorem endoscopic_quasi (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (r : Option ℝ) : A.endoscopic i r = A.ordinary i r := by
  rw [endoscopic, ite_eq_left hq, A.residual_eq, add_sub_cancel]

theorem endoscopic_other (i : ι) (hq : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (r : Option ℝ) : A.endoscopic i r = A.proper i r := by
  rw [endoscopic, ite_eq_right hq, add_zero]

/-- Dependence only on the matching pair, given the lower stability
hypothesis and the comparison of orbital rows on this link. -/
theorem transferred_match (i : ι) (c : (A.site i).Proper) (r : Option ℝ)
    (R : (A.link i c).Rows)
    (hs : (A.site (A.next i c)).model.unstable ≤
      LinearMap.ker (A.residual (A.next i c) (A.move i c r)))
    {f : (A.link i c).setup.source.At (A.site i).level.V}
    {g : (A.link i c).setup.target.At (A.site i).level.V}
    (h : IsTransferAt (A.link i c).transfer (A.site i).level.V f g) :
    A.transferred i c r ((A.link i c).source.atLevel f) =
      A.residual (A.next i c) (A.move i c r) ((A.link i c).target.atLevel g) :=
  (A.link i c).eval_match R _ hs h

/-- Translation on the whole line is bijective, so no lower radius
condition is needed here. -/
theorem hasSum_residual (i : ι) (x : (A.site i).Test) :
    HasSum (fun t : ℝ => A.residual i (some t) x) (A.residual i none x) := by
  induction i using (measure A.rank).wf.induction with
  | h i ih =>
    simp only [A.residual_eq i, LinearMap.sub_apply, A.proper_apply]
    refine ((A.site i).formulas.hasSum_atRadius x).sub (hasSum_sum fun c _ => ?_)
    exact ((Equiv.addRight ((A.link i c).shift : ℝ)).hasSum_iff.mpr
      (ih (A.next i c) (A.decrease i c) ((A.link i c).representative x))).mul_left _

theorem hasSum_proper (i : ι) (x : (A.site i).Test) :
    HasSum (fun t : ℝ => A.proper i (some t) x) (A.proper i none x) := by
  simp only [A.proper_apply]
  refine hasSum_sum fun c _ => ?_
  exact ((Equiv.addRight ((A.link i c).shift : ℝ)).hasSum_iff.mpr
    (A.hasSum_residual (A.next i c) ((A.link i c).representative x))).mul_left _

theorem hasSum_endoscopic (i : ι) (x : (A.site i).Test) :
    HasSum (fun t : ℝ => A.endoscopic i (some t) x) (A.endoscopic i none x) := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · simp only [A.endoscopic_quasi i hq]
    exact (A.site i).formulas.hasSum_atRadius x
  · simp only [A.endoscopic_other i hq]
    exact A.hasSum_proper i x

/-- The proper contributions below their respective shifts. -/
def correction (i : ι) (x : (A.site i).Test) : ℂ :=
  ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c *
    ∑' t : Set.Iio ((A.link i c).shift : ℝ),
      A.residual (A.next i c) (some t.val) ((A.link i c).representative x)

theorem hasSum_proper_sub (i : ι) (x : (A.site i).Test) :
    HasSum (fun t : ℝ≥0 => A.proper i (some t.val) x)
      (A.proper i none x - A.correction i x) := by
  simp only [A.proper_apply, correction, ← Finset.sum_sub_distrib, ← mul_sub]
  refine hasSum_sum fun c _ => ?_
  exact (InvariantRadius.shifted_sub
    (A.hasSum_residual (A.next i c) ((A.link i c).representative x))
      ((A.link i c).shift : ℝ)).mul_left _

theorem hasSum_residual_add (i : ι) (x : (A.site i).Test) :
    HasSum (fun t : ℝ≥0 => A.residual i (some t.val) x)
      (A.residual i none x + A.correction i x) := by
  simp only [A.residual_eq i, LinearMap.sub_apply]
  rw [show A.ordinary i none x - A.proper i none x + A.correction i x =
    A.ordinary i none x - (A.proper i none x - A.correction i x) by abel]
  exact ((A.site i).formulas.hasSum_nonneg x).sub (A.hasSum_proper_sub i x)

theorem hasSum_stable_iff (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (x : (A.site i).Test) :
    HasSum (fun t : ℝ≥0 => A.stable i hq (some t.val) x) (A.stable i hq none x) ↔
      A.correction i x = 0 := by
  have h := A.hasSum_residual_add i x
  constructor
  · intro H
    exact add_left_cancel ((h.unique H).trans (add_zero _).symm)
  · intro H
    rw [H, add_zero] at h
    exact h

theorem hasSum_endoscopic_iff (i : ι) (x : (A.site i).Test) :
    HasSum (fun t : ℝ≥0 => A.endoscopic i (some t.val) x) (A.endoscopic i none x) ↔
      (A.site i).S.G.toMultipleGroup.IsQuasiSplit ∨ A.correction i x = 0 := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · simp only [A.endoscopic_quasi i hq]
    exact iff_of_true ((A.site i).formulas.hasSum_nonneg x) (Or.inl hq)
  · simp only [A.endoscopic_other i hq, hq, false_or]
    have h := A.hasSum_proper_sub i x
    constructor
    · intro H
      exact sub_eq_self.mp (h.unique H)
    · intro H
      rw [H, sub_zero] at h
      exact h

end Diagram
end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction
