import Langlands.Stabilization.Geometric.OrbitalMeasureExpansion

/-! # A Levi orbital measure on the ambient height subgroup -/

noncomputable section

open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration Topology

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.OrbitalLift.QuotientMeasure

variable {L M : Type u} [Group L] [TopologicalSpace L] [MeasurableSpace L]
    [Group M] [MeasurableSpace M] {x : L} (m : QuotientMeasure x) (e : L →* M)

/-- Push the quotient measure through the ordinary orbit map, then through
an embedding of the Levi height subgroup into the ambient Levi. -/
def onLevi : Measure M := m.image.map e

variable [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [BorelSpace L] (hc : ConjugacyMeasureStatement.{u})

include hc m

theorem orbit_embedding :
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id L) x))
    MeasurableEmbedding (twistedOrbitFunction (MonoidHom.id L) x id) :=
  ((hc x 0 (by intro g; simp)).2.2 m).1

theorem onLevi_nonzero (he : Measurable e) : m.onLevi e ≠ 0 := by
  let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id L) x))
  exact (Measure.map_ne_zero_iff he.aemeasurable).mpr
    ((Measure.map_ne_zero_iff (m.orbit_embedding hc).measurable.aemeasurable).mpr m.nonzero)

theorem onLevi_orbit (he : MeasurableEmbedding e) :
    ∀ᵐ a ∂m.onLevi e, IsConj (e x) a := by
  let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id L) x))
  have hp := m.orbit_embedding hc
  have h := he.comp hp
  unfold onLevi image
  rw [Measure.map_map he.measurable hp.measurable]
  filter_upwards [ae_map_mem_range h.measurableSet_range h.measurable.aemeasurable] with a ha
  obtain ⟨q,rfl⟩ := ha
  induction q using Quotient.inductionOn with
  | h g =>
    refine isConj_iff.mpr ⟨(e g)⁻¹, ?_⟩
    change _ = e (g⁻¹ * x * g)
    rw [inv_inv, map_mul, map_mul, map_inv]

/-- Conjugation by every ambient Levi element acts on the image by
conjugation by a Levi height element. This suffices for invariance. -/
theorem onLevi_invariant [TopologicalSpace M] [IsTopologicalGroup M]
    [SecondCountableTopology M] [BorelSpace M] (he : Measurable e)
    (lift : ∀ g : M, ∃ l : L, ∀ t, g⁻¹ * e t * g = e (l⁻¹ * t * l)) :
    ConjugacyInvariant (m.onLevi e) := by
  let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id L) x))
  let p := twistedOrbitFunction (MonoidHom.id L) x id
  have hp : Measurable p := (m.orbit_embedding hc).measurable
  intro g
  obtain ⟨l,hl⟩ := lift g
  let c := fun t : M => g⁻¹ * t * g
  have hg : Measurable c := ((continuous_const.mul continuous_id).mul_const g).measurable
  have heq : c ∘ (e ∘ p) = (e ∘ p) ∘ Langlands.Induction.quotientRight _ l := by
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      change g⁻¹ * e (a⁻¹ * x * a) * g = e ((a * l)⁻¹ * x * (a * l))
      rw [hl, mul_inv_rev]
      simp only [mul_assoc]
  unfold onLevi image
  rw [Measure.map_map he hp, Measure.map_map hg (he.comp hp), heq,
    ← Measure.map_map (he.comp hp) (m.invariant l).measurable, (m.invariant l).map_eq]

/-- A family of convergent orbital integrals with continuous tests nonzero
at every point gives local finiteness of the orbit measure. -/
theorem image_finite_of_tests
    (ht : ∀ a : L, ∃ f : L → ℂ, ContinuousAt f a ∧ f a ≠ 0 ∧ m.Converges f) :
    IsFiniteMeasureOnCompacts m.image := by
  let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id L) x))
  have h : IsLocallyFiniteMeasure m.image := by
    constructor
    intro a
    obtain ⟨f,hf,ha,hi⟩ := ht a
    have H : Integrable f m.image := by
      apply (m.orbit_embedding hc).integrable_map_iff.mpr
      rw [show f ∘ twistedOrbitFunction (MonoidHom.id L) x id =
          twistedOrbitFunction (MonoidHom.id L) x f from by
            funext q; exact Quotient.inductionOn q (fun _ => rfl)]
      exact hi
    have hpos := norm_pos_iff.mpr ha
    refine ⟨_, ?_, H.measure_norm_ge_lt_top (half_pos hpos)⟩
    exact (hf.norm.eventually (lt_mem_nhds (half_lt_self hpos))).mono fun _ h => h.le
  infer_instance

theorem onLevi_finite [TopologicalSpace M] [T2Space M] [BorelSpace M]
    (he : IsClosedEmbedding e)
    (ht : ∀ a : L, ∃ f : L → ℂ, ContinuousAt f a ∧ f a ≠ 0 ∧ m.Converges f) :
    IsFiniteMeasureOnCompacts (m.onLevi e) := by
  have := m.image_finite_of_tests hc ht
  constructor
  intro C hC
  rw [onLevi, Measure.map_apply he.continuous.measurable hC.measurableSet]
  exact (he.isCompact_preimage hC).measure_lt_top

/-- Only values on conjugates of the representative enter this comparison. -/
theorem onLevi_eval (he : MeasurableEmbedding e) (f : L → ℂ) (F : M → ℂ)
    (h : ∀ t : L, F (e (t⁻¹ * x * t)) = f (t⁻¹ * x * t)) :
    (∫ a, F a ∂m.onLevi e) = m.eval f := by
  let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id L) x))
  rw [onLevi, he.integral_map, image, (m.orbit_embedding hc).integral_map]
  unfold eval orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  exact Quotient.inductionOn q h

end Langlands.Stabilization.Geometric.OrbitalLift.QuotientMeasure
