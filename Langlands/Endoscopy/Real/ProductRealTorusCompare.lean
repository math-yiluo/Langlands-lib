import Langlands.Endoscopy.Real.ProductRealLineTrace

/-! # Detecting the full orthogonal Weil class by the compact torus test -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean RealWeil _root_.Matrix CM Cartan

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum} {n : ℕ}
  {α : LRep .archimedean RealWeil (2 * (s.NS / 2))} {β : LRep .archimedean RealWeil n}

/-- The unit complex number with the same argument. -/
def unitPart (z : ComplexWeil) : Circle :=
  ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr z.ne_zero)]⟩

theorem unitPart_neg (z : ComplexWeil) : unitPart (-z) = -unitPart z := by
  apply Circle.ext
  change ((-z : ℂˣ) : ℂ) / (‖((-z : ℂˣ) : ℂ)‖ : ℂ) = -((z : ℂ) / (‖(z : ℂ)‖ : ℂ))
  rw [Units.val_neg, norm_neg, neg_div]

private theorem angular_unitPart (l : ℕ) (z : ComplexWeil) :
    RealPlane.angular l (Circle.toUnits (unitPart z)) = RealPlane.angular l z := by
  apply Units.ext
  rw [RealPlane.angular_apply, RealPlane.angular_apply]
  change ((unitPart z : ℂ) / (‖(unitPart z : ℂ)‖ : ℂ)) ^ l = _
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]; rfl

private theorem row_unitPart (a : Kind) (l : ℕ) (z : ComplexWeil) :
    weilTrace (rowRep a l) (ofComplex z) = weilCircleTrace (rowRep a l) (unitPart z) := by
  have hp : weilTrace (RealPlane.parameter (RealPlane.angular l)) (ofComplex z) =
      weilCircleTrace (RealPlane.parameter (RealPlane.angular l)) (unitPart z) := by
    change trace (RealPlane.gl (RealPlane.angular l) (ofComplex z)).val =
      trace (RealPlane.gl (RealPlane.angular l) (ofComplex (Circle.toUnits (unitPart z)))).val
    rw [RealPlane.gl_complex, RealPlane.gl_complex, RealPlane.angular_star, RealPlane.angular_star,
      angular_unitPart]
  cases a with
  | line ε =>
    change trace (RealLine.gl ε (ofComplex z)).val =
      trace (RealLine.gl ε (ofComplex (Circle.toUnits (unitPart z)))).val
    rw [trace_fin_one, trace_fin_one]; rfl
  | orthogonal => exact hp
  | symplectic => exact hp

theorem Discrete.trace_complex (hx : Discrete D x k) (z : ComplexWeil) :
    sumWeilTrace x (ofComplex z) = sumCircleTrace x (unitPart z) := by
  let ρ := fun i : s.I => rowRep (s.kind i) (k i)
  have he : realRows s k = fun i => lClassOf (ρ i) := funext fun i => (rowRep_class _ _).symm
  rw [(weightModel_iff _ _ _).mp hx.weightModel, realSum, he, sumWeilTrace_representatives,
    sumCircleTrace_representatives]
  exact Finset.sum_congr rfl fun _ _ => row_unitPart _ _ z

theorem AngularFactors.trace_complex (hf : AngularFactors s x α β) (hx : Discrete D x k)
    (z : ComplexWeil) : weilTrace β (ofComplex z) = weilCircleTrace β (unitPart z) := by
  have hp := hf.project (ofComplex z)
  rw [minusOne, ← map_mul, neg_one_mul, hx.trace_complex, hx.trace_complex, unitPart_neg,
    show (realMark s.eta (ofComplex z) : ℂ) = 1 from rfl, one_pow, one_mul] at hp
  rw [hf.trace_eq]
  exact hp.symm

namespace Cartan

private theorem res_unitPart (b : CircleCocycle) (z : ComplexWeil) :
    b.res (Circle.toUnits (unitPart z)) = b.res z := by
  let r := Units.mk0 (‖(z : ℂ)‖ : ℂ) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
  have hr : star r = r := Units.ext (Complex.conj_ofReal _)
  have hd : Circle.toUnits (unitPart z) = z / r := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    rfl
  rw [hd, map_div, b.res_fixed r hr, div_one]

namespace TorusCocycle

variable (c : TorusCocycle s)

theorem lift_unitPart (z : ComplexWeil) :
    weilTrace c.lift (ofComplex z) = weilCircleTrace c.lift (unitPart z) := by
  rw [weilTrace, weilCircleTrace, lift_trace_complex, lift_trace_complex]
  simp only [standardTrace, res_unitPart]

variable {γ : LRep .archimedean RealWeil s.NO}

/-- In an angular factorization of a discrete real sum, matching the circle
already matches the entire standard representation up to general linear conjugacy. -/
theorem lift_class_iff_circle (hx : Discrete D x k) (hf : AngularFactors s x α γ) :
    lClassOf c.lift = lClassOf γ ↔ weilCircleTrace c.lift = weilCircleTrace γ := by
  refine ⟨weilCircleTrace_congr, fun h => weilTrace_iff.mp ?_⟩
  funext w
  rcases cases_complex_j w with he | he
  · rw [he, lift_unitPart, hf.trace_complex hx, h]
  · have hw : w.parity = true := congrArg parity he
    rw [hf.trace_odd hx w hw]
    exact c.lift_trace_odd w hw

theorem lift_class_iff (hx : Discrete D x k) (hf : AngularFactors s x α γ) :
    lClassOf c.lift = lClassOf γ ↔
      ∃ e : Index s → ℤ, c.Cohomologous (ofWeights e) ∧ SignedSpectrum x e := by
  rw [lift_class_iff_circle c hx hf, lift_circle_iff c hx hf]

theorem exists_lift (hx : Discrete D x k) (hf : AngularFactors s x α γ) :
    ∃ b : TorusCocycle s, lClassOf b.lift = lClassOf γ := by
  let e := hx.chamber.exponent (1,fun _ => false)
  exact ⟨ofWeights e, ((ofWeights e).lift_class_iff hx hf).mpr
    ⟨e, (cohomologous_iff _ _).mpr rfl, hx.chamber.signedSpectrum hx _⟩⟩

theorem lift_class_congr {d : TorusCocycle s} (h : c.Cohomologous d) :
    lClassOf c.lift = lClassOf d.lift := by
  apply weilTrace_iff.mp
  funext w
  rcases cases_complex_j w with he | he
  · rw [he, lift_unitPart, lift_unitPart, lift_circle, lift_circle, (cohomologous_iff _ _).mp h]
  · have hw : w.parity = true := congrArg parity he
    exact (c.lift_trace_odd w hw).trans (d.lift_trace_odd w hw).symm

end TorusCocycle

end Cartan

end Langlands.Endoscopy.Real.ProductGlobalization
