import Langlands.Endoscopy.GenericIntertwining.CellProbe
import Langlands.Endoscopy.GenericIntertwining.SmoothRead

/-! # Separate parameters for the weak Weyl integral and the Jacquet test -/

noncomputable section

open Filter Topology MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining.Lift.JacquetLine

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Subgroup G} {D P : Parabolic G}
    {π : ℂ → Representation ℂ D.M V} {w : Lift D P} (y : w.JacquetLine K π)

/-- A parabolic and compact factor for each target Jacquet integration point. -/
def factors (n : y.right.domain) : P.P × K :=
  let h := y.target.iwasawa (y.right.long⁻¹ * (n : G))
  (h.choose, h.choose_spec.choose)

omit [BorelSpace G] in
theorem factors_mul (n : y.right.domain) :
    y.right.long⁻¹ * (n : G) = ((y.factors n).1 : G) * ((y.factors n).2 : G) :=
  (y.target.iwasawa _).choose_spec.choose_spec

/-- Test at parameter `t` after parabolic covariance. -/
def parabolicTest (t : ℂ) (p : P.P) : Module.Dual ℂ V :=
  y.ωw.comp (twist P.half.toMonoidHom ((w.act (π t)).comp P.split.projection) p)

variable [LocallyCompactSpace D.M] [MeasurableSpace w.domain]
    (μ : Measure w.domain) {z : ℂ} (hs : IsSmooth (π z)) (f : D.sections (π z))

/-- The inner integral evaluates the compact restriction at the fixed Weyl
parameter `z`. The target inducing action in the test uses `t`. -/
def outerIntegrand (t : ℂ) (n : y.right.domain) : ℂ :=
  (∫ q, w.scalarRead hs f ((y.factors n).2 : G) (y.parabolicTest t (y.factors n).1) q ∂μ) *
    (y.ρ (Subgroup.inclusion y.right.le n) : ℂ)⁻¹

def iterated (t : ℂ) : ℂ := ∫ n, y.outerIntegrand μ hs f t n ∂y.right.μ

variable {μ} {J : (D.ind (π z)).IntertwiningMap (P.ind (w.act (π z)))}

theorem outerIntegrand_eq (hj : w.Realizes (π z) μ J)
    {F : ∀ t, P.sections (w.act (π t))}
    (hF : P.toLevi.Flat K (fun t => w.act (π t)) F) (he : F z = J f) (t : ℂ) :
    y.outerIntegrand μ hs f t = y.right.integrand y.ρ P (w.act (π t)) y.ωw (F t) := by
  funext n
  unfold outerIntegrand JacquetCell.integrand
  rw [(w.integral_scalarRead hj hs f _ _).2, ← he, y.factors_mul n, OpenCell.eval_mul]
  have h := hF z t _ (y.factors n).2.property
  exact congrArg (fun v => y.parabolicTest t (y.factors n).1 v *
    (y.ρ (Subgroup.inclusion y.right.le n) : ℂ)⁻¹) h

/-- At a fixed point of Weyl convergence the outer integral is absolutely
convergent on the original target region. Its analytic continuation takes
the desired target value at the diagonal. -/
theorem iterated_spec (hj : w.Realizes (π z) μ J)
    (ht : P.toLevi.HasFlatExtensions K (fun t => w.act (π t))) :
    ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a y.S ∧
      (∀ t ∈ y.B', Integrable (y.outerIntegrand μ hs f t) y.right.μ ∧
        y.iterated μ hs f t = a t) ∧ a z = (y.Ωw z).val (J f) := by
  obtain ⟨F, hF, he⟩ := ht z (J f)
  refine ⟨fun t => (y.Ωw t).val (F t), y.target.analytic F (fun t => hF t 0),
    fun t h => ?_, congrArg (y.Ωw z).val he⟩
  unfold iterated
  rw [y.outerIntegrand_eq hs f hj hF he t]
  exact y.target.integral t h (F t)

/-- A scalar calculation can use a quotient, with both functions analytic
in the target variable. The denominator need only be nonzero at the diagonal. -/
theorem diagonal (hj : w.Realizes (π z) μ J)
    (ht : P.toLevi.HasFlatExtensions K (fun t => w.act (π t))) (hz : z ∈ y.S)
    {a b : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a y.S) (hb : AnalyticOnNhd ℂ b y.S)
    (hi : ∀ t ∈ y.B', b t * y.iterated μ hs f t = a t) :
    b z * (y.Ωw z).val (J f) = a z := by
  obtain ⟨r, hr, hv, he⟩ := y.iterated_spec hs f hj ht
  obtain ⟨t, h⟩ := y.target.nonempty
  rw [← he]
  apply (hb.mul hr).eqOn_of_preconnected_of_eventuallyEq ha y.target.connected
    (y.target.region h) _ hz
  filter_upwards [y.target.openRegion.mem_nhds h] with s h'
  exact (congrArg (b s * ·) (hv s h').2.symm).trans (hi s h')

/-- A test solely in terms of the two scalar integrations and analytic
functions of the second variable, at one fixed first parameter. -/
structure Calculation (μ : Measure w.domain) {z : ℂ} (hs : IsSmooth (π z))
    (f : D.sections (π z)) (c : ℂ) where
  numerator : ℂ → ℂ
  denominator : ℂ → ℂ
  top : AnalyticOnNhd ℂ numerator y.S
  bottom : AnalyticOnNhd ℂ denominator y.S
  integral : ∀ t ∈ y.B', denominator t * y.iterated μ hs f t = numerator t
  regular : denominator z ≠ 0
  value : c * numerator z = denominator z

theorem Calculation.compare {y : w.JacquetLine K π} {hs : IsSmooth (π z)}
    {f : D.sections (π z)} {c : ℂ} (a : y.Calculation μ hs f c)
    (hj : w.Realizes (π z) μ J)
    (ht : P.toLevi.HasFlatExtensions K (fun t => w.act (π t))) (hz : z ∈ y.S) :
    c * (y.Ωw z).val (J f) = 1 := by
  apply mul_left_cancel₀ a.regular
  rw [mul_left_comm, y.diagonal hs f hj ht hz a.top a.bottom a.integral, a.value, mul_one]

/-- An accumulating set in the Weyl convergence locus suffices, even
when it is disjoint from the target Jacquet convergence locus. -/
def probeOfIterated (A : ∀ z, (D.ind (π z)).IntertwiningMap (P.ind (w.act (π z))))
    (C : ℂ → ℂ) (hd : Module.finrank ℂ (Whittaker.functionals y.U y.ρ (D.ind (π 0))) = 1)
    (W : y.left.Window y.ρ D K) (h₀ : IsSmooth ((π 0).comp D.split.projection))
    (v : V) (hv : y.ω v ≠ 0)
    (ht : P.toLevi.HasFlatExtensions K (fun t => w.act (π t)))
    (hc : ∃ s ∈ y.S, ∃ᶠ z in 𝓝[≠] s, w.Realizes (π z) μ (A z) ∧
      ∃ hz : IsSmooth (π z), Nonempty (y.Calculation μ hz (W.test y.source h₀ v z) (C z))) :
    y.Probe A C := by
  apply y.probeOfWindow A C hd W h₀ v hv
  obtain ⟨s, hs₀, he⟩ := hc
  refine ⟨s, hs₀, (he.and_eventually (mem_nhdsWithin_of_mem_nhds
    (y.source.openSet.mem_nhds hs₀))).mono ?_⟩
  rintro z ⟨⟨hj, _, ⟨a⟩⟩, hz⟩
  exact a.compare hj ht hz

end Langlands.Endoscopy.GenericIntertwining.Lift.JacquetLine
