import Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral
import Langlands.Endoscopy.GenericIntertwining.Models
import Langlands.HarmonicAnalysis.SmoothWeakFubini

/-! # Multiplication of Weyl integrals with specified representatives -/

noncomputable section

open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General HarmonicAnalysis.SmoothWeakIntegral

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The discrepancy is on the right of the product of representatives.
Its centrality is required in the full source Levi. -/
structure LiftProduct (a : Lift D E) (b : Lift E F) (w : Lift D F) where
  z : D.M
  central : z ∈ Subgroup.center D.M
  rep : w.rep = b.rep * a.rep * z

namespace LiftProduct

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  (p : LiftProduct a b w) (π : Representation ℂ D.M V)

omit [LocallyCompactSpace G] in
include p in
theorem levi_symm (m : F.M) : w.levi.symm m = a.levi.symm (b.levi.symm m) := by
  have hh : w.levi.symm m = p.z⁻¹ * a.levi.symm (b.levi.symm m) * p.z := by
    apply Subtype.ext
    change w.rep⁻¹ * (m : G) * w.rep =
      (p.z : G)⁻¹ * (a.rep⁻¹ * (b.rep⁻¹ * m * b.rep) * a.rep) * p.z
    rw [p.rep, mul_inv_rev, mul_inv_rev]
    simp only [mul_assoc]
  rw [hh, mul_assoc, Subgroup.mem_center_iff.mp p.central, inv_mul_cancel_left]

omit [LocallyCompactSpace G] in
include p in
/-- Equality of the two transported actions on the original carrier. -/
theorem act : w.act π = b.act (a.act π) := by
  ext m v
  change π (w.levi.symm m) v = π (a.levi.symm (b.levi.symm m)) v
  rw [p.levi_symm]

/-- The discrepancy, regarded as an element of the source parabolic. -/
abbrev discrepancy : D.P := Subgroup.inclusion D.split.levi_le p.z

/-- Normalized parabolic action on the inducing carrier. -/
abbrev inducing : Representation ℂ D.P V :=
  twist D.half.toMonoidHom (π.comp D.split.projection)

/-- The correction is the normalized inducing action at the inverse discrepancy. -/
def correction : π.IntertwiningMap π where
  toLinearMap := inducing π p.discrepancy⁻¹
  isIntertwining' m := by
    have hz : D.split.projection p.discrepancy = p.z := D.split.projection_levi p.z
    have hc : m * p.z⁻¹ = p.z⁻¹ * m :=
      Subgroup.mem_center_iff.mp ((Subgroup.center D.M).inv_mem p.central) m
    apply LinearMap.ext
    intro v
    change (D.half.toMonoidHom p.discrepancy⁻¹ : ℂ) • π (D.split.projection p.discrepancy⁻¹) (π m v) =
      π m ((D.half.toMonoidHom p.discrepancy⁻¹ : ℂ) • π (D.split.projection p.discrepancy⁻¹) v)
    rw [map_inv D.split.projection, hz, map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply,
      ← map_mul, ← map_mul, hc]

/-- The corresponding change on the final inducing representation. -/
def align : (b.act (a.act π)).Equiv (w.act π) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (p.correction π).toLinearMap (inducing π p.discrepancy)
      (by
        change inducing π p.discrepancy⁻¹ * inducing π p.discrepancy = 1
        rw [← map_mul, inv_mul_cancel, map_one])
      (by
        change inducing π p.discrepancy * inducing π p.discrepancy⁻¹ = 1
        rw [← map_mul, mul_inv_cancel, map_one]))
    (by
      intro m
      rw [p.act π]
      exact (p.correction π).isIntertwining' (a.levi.symm (b.levi.symm m)))

theorem correction_eval (f : D.sections π) (x : G) :
    D.eval π f ((p.z : G)⁻¹ * x) = p.correction π (D.eval π f x) :=
  f.1.2 p.discrepancy⁻¹ x

@[simp] theorem correction_one (h : p.z = 1) (v : V) : p.correction π v = v := by
  change inducing π p.discrepancy⁻¹ v = v
  rw [discrepancy, h, map_one, inv_one, map_one]
  rfl

end LiftProduct

/-- The integration domain of a Weyl lift. -/
abbrev Lift.domain (a : Lift D E) := WeylQuotient D.N E.N a.rep

/-- Representatives of the two left quotients for which multiplication
after conjugation lands in the final radical. -/
structure WeylProductCoordinates (a : Lift D E) (b : Lift E F) where
  u : a.domain → E.N
  v : b.domain → F.N
  section_u : ∀ x, Quotient.mk _ (u x) = x
  section_v : ∀ y, Quotient.mk _ (v y) = y
  mem : ∀ x y, b.rep * (u x : G) * b.rep⁻¹ * (v y : G) ∈ F.N

/-- Multiply the root coordinates and project to the single quotient. -/
def WeylProductCoordinates.chart (c : WeylProductCoordinates a b) (w : Lift D F)
    (t : a.domain × b.domain) : w.domain :=
  Quotient.mk _ (⟨_, c.mem t.1 t.2⟩ : F.N)

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- The unnormalized integral formula on all sections and at every point. -/
def Lift.Realizes (a : Lift D E) (π : Representation ℂ D.M V)
    [MeasurableSpace a.domain] (μ : Measure a.domain)
    (J : (D.ind π).IntertwiningMap (E.ind (a.act π))) : Prop :=
  ∀ (f : D.sections π) (g : G), HasWeylIntegral π D.N E.N a.rep μ
    (D.eval π f) g (E.eval (a.act π) (J f) g)

namespace LiftProduct

variable (p : LiftProduct a b w) (π : Representation ℂ D.M V)
  (c : WeylProductCoordinates a b)
  [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
  {μ : Measure a.domain} {ν : Measure b.domain} {ξ : Measure w.domain}
  {J₁ : (D.ind π).IntertwiningMap (E.ind (a.act π))}
  {J₂ : (E.ind (a.act π)).IntertwiningMap (F.ind (b.act (a.act π)))}
  {J : (D.ind π).IntertwiningMap (F.ind (w.act π))}

omit [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain] in
/-- Evaluate the single integrand in the two successive coordinates. -/
theorem eval_chart (f : D.sections π) (g : G) (H : w.domain → V)
    (hH : ∀ n : F.N, H (Quotient.mk _ n) = D.eval π f (w.rep⁻¹ * n * g))
    (x : a.domain) (y : b.domain) :
    H (c.chart w (x, y)) =
      p.correction π (D.eval π f (a.rep⁻¹ * c.u x * (b.rep⁻¹ * c.v y * g))) := by
  rw [WeylProductCoordinates.chart, hH, ← p.correction_eval]
  congr 1
  change w.rep⁻¹ * (b.rep * (c.u x : G) * b.rep⁻¹ * (c.v y : G)) * g = _
  rw [p.rep]
  group

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- A measure-preserving chart pulls back the weak integral, including its
absolute convergence on every scalar test. -/
theorem integral_chart (h : MeasurePreserving (c.chart w) (μ.prod ν) ξ)
    {H : w.domain → V} {t : V} (hH : HasIntegral π ξ H t) :
    HasIntegral π (μ.prod ν) (fun z => H (c.chart w z)) t := by
  intro ℓ
  refine ⟨h.integrable_comp_of_integrable (hH ℓ).1, ?_⟩
  have hm := (hH ℓ).1.aestronglyMeasurable
  rw [← h.map_eq] at hm
  rw [← integral_map h.measurable.aemeasurable hm, h.map_eq]
  exact (hH ℓ).2

variable [SFinite μ] [SFinite ν]

/-- Composition on the absolute convergence domain, with the normalized
action of the central discrepancy on the output. -/
theorem eq_comp (hM : IsClosed (D.M : Set G)) (hπ : IsSmooth π)
    (hc : MeasurePreserving (c.chart w) (μ.prod ν) ξ)
    (h₁ : a.Realizes π μ J₁) (h₂ : b.Realizes (a.act π) ν J₂)
    (h : w.Realizes π ξ J) :
    J = (F.map (p.align π)).comp (J₂.comp J₁) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨H, hH, ht⟩ := h f g
  obtain ⟨K, hK, hs⟩ := h₂ (J₁ f) g
  have ht' := integral_chart π c hc ht
  have hs' := ((hasIntegral_comp_continuousMulEquiv_iff π a.levi.symm ν K _).mp
    hs).map (p.correction π)
  refine ht'.unique (Plancherel.StandardIntertwining.compactCofinal hM) hπ
    (hs'.prod (fun ℓ => (ht' ℓ).1) ?_)
  refine Filter.Eventually.of_forall fun y => ?_
  obtain ⟨L, hL, hr⟩ := h₁ f (b.rep⁻¹ * c.v y * g)
  have hy := hK (c.v y)
  rw [c.section_v] at hy
  have he : (fun x => H (c.chart w (x, y))) = (fun x => p.correction π (L x)) := by
    funext x
    have hx := hL (c.u x)
    rw [c.section_u] at hx
    rw [p.eval_chart π c f g H hH, hx]
  rw [he, hy]
  exact hr.map (p.correction π)

omit [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain] in
/-- For multiplicative representatives there is no correction on section
values, even though the target representations are presented differently. -/
theorem map_align_eval (h : p.z = 1) (f : F.sections (b.act (a.act π))) (g : G) :
    F.eval (w.act π) (F.map (p.align π) f) g = F.eval (b.act (a.act π)) f g :=
  p.correction_one π h _

/-- Pointwise composition of local coefficients, using the pullback of
the final functional along the actual representative correction. -/
theorem coefficient_comp (hM : IsClosed (D.M : Set G)) (hπ : IsSmooth π)
    (hc : MeasurePreserving (c.chart w) (μ.prod ν) ξ)
    (h₁ : a.Realizes π μ J₁) (h₂ : b.Realizes (a.act π) ν J₂)
    (h : w.Realizes π ξ J) {U : Subgroup G} {χ : U →* ℂˣ}
    (Ω : Whittaker.functionals U χ (D.ind π))
    (Ω₁ : Whittaker.functionals U χ (E.ind (a.act π)))
    (Ω₂ : Whittaker.functionals U χ (F.ind (w.act π)))
    (C₁ C₂ : ℂ) (hC₁ : ∀ f, C₁ * Ω₁.val (J₁ f) = Ω.val f)
    (hC₂ : ∀ f, C₂ * Ω₂.val (F.map (p.align π) (J₂ f)) = Ω₁.val f)
    (f : D.sections π) : (C₁ * C₂) * Ω₂.val (J f) = Ω.val f := by
  rw [p.eq_comp π c hM hπ hc h₁ h₂ h, mul_assoc]
  exact (congrArg (C₁ * ·) (hC₂ (J₁ f))).trans (hC₁ f)

end LiftProduct

end Langlands.Endoscopy.GenericIntertwining
