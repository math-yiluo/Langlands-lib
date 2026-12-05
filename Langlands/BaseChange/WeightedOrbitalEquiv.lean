import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.TraceFormula.AbstractSimpleWeightedStatement

/-! # Weighted orbital integrals under a continuous group isomorphism

Let `e : G ≃ₜ* G'` be an isomorphism of topological groups and `δ ∈ G`. Then `e` maps the
centralizer of `δ` onto that of `e δ`, and the left coset spaces correspond. Pushing a compatible
triple of measures for `δ` forward along `e` gives a compatible triple for `e δ`, and for a
character `ω'` of `G'` trivial on the centralizer of `e δ`, the `ω'`-weighted orbital integral of
`f` at `e δ` for the pushed-forward quotient measure is the `ω' ∘ e`-weighted orbital integral of
`f ∘ e` at `δ`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

universe u v

namespace WeightedOrbitalEquiv

variable {G : Type u} {G' : Type v} [Group G] [Group G']
  [TopologicalSpace G] [TopologicalSpace G']
variable (e : G ≃ₜ* G') (δ : G)

/-- The isomorphism of centralizers `C_δ ≃ₜ* C_{e δ}` induced by `e`. -/
abbrev centralizerEquiv :
    twistedCentralizer (MonoidHom.id G) δ ≃ₜ* twistedCentralizer (MonoidHom.id G') (e δ) :=
  twistedCentralizerEquiv e (MonoidHom.id G) (MonoidHom.id G') (fun _ => rfl) δ

/-- The homeomorphism of coset spaces `C_δ \ G ≃ₜ C_{e δ} \ G'` induced by `e`. -/
abbrev quotientEquiv :
    LeftQuotient (twistedCentralizer (MonoidHom.id G) δ) ≃ₜ
      LeftQuotient (twistedCentralizer (MonoidHom.id G') (e δ)) :=
  twistedOrbitQuotientEquiv e (MonoidHom.id G) (MonoidHom.id G') (fun _ => rfl) δ

/-- A character of `G'` trivial on the centralizer of `e δ` pulls back to a character of `G`
trivial on the centralizer of `δ`. -/
theorem comp_eq_one_of_mem_centralizer (ω' : G' →* Circle)
    (hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id G') (e δ), ω' c = 1) :
    ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, (ω'.comp (e : G →* G')) c = 1 := fun c hc =>
  hω' _ (centralizerEquiv e δ ⟨c, hc⟩).2

/-- The weighted orbit function at `e δ`, read through the coset homeomorphism, is the weighted
orbit function at `δ` of the pulled-back data. -/
theorem weightedOrbitFunction_comp_quotientEquiv (ω' : G' →* Circle)
    (hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id G') (e δ), ω' c = 1) (f : G' → ℂ) :
    weightedOrbitFunction ω' (e δ) hω' f ∘ quotientEquiv e δ =
      weightedOrbitFunction (ω'.comp (e : G →* G')) δ
        (comp_eq_one_of_mem_centralizer e δ ω' hω') (f ∘ e) := by
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change (ω' (e x) : ℂ) * f ((e x)⁻¹ * e δ * e x) = (ω' (e x) : ℂ) * f (e (x⁻¹ * δ * x))
    rw [map_mul, map_mul, map_inv]

variable [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
  [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G') (e δ)))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G') (e δ)))]

/-- Change of variables: integrability and the value of the weighted orbital integral are
preserved when the quotient measure is pushed forward along `e`. -/
theorem integrable_and_weightedOrbitalIntegral_map (ω' : G' →* Circle)
    (hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id G') (e δ), ω' c = 1)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (f : G' → ℂ) :
    (Integrable (weightedOrbitFunction ω' (e δ) hω' f) (ν.map (quotientEquiv e δ)) ↔
      Integrable (weightedOrbitFunction (ω'.comp (e : G →* G')) δ
        (comp_eq_one_of_mem_centralizer e δ ω' hω') (f ∘ e)) ν) ∧
    weightedOrbitalIntegral ω' (e δ) hω' (ν.map (quotientEquiv e δ)) f =
      weightedOrbitalIntegral (ω'.comp (e : G →* G')) δ
        (comp_eq_one_of_mem_centralizer e δ ω' hω') ν (f ∘ e) := by
  let eQ := (quotientEquiv e δ).toMeasurableEquiv
  have hfun := weightedOrbitFunction_comp_quotientEquiv e δ ω' hω' f
  constructor
  · change Integrable _ (Measure.map eQ ν) ↔ _
    rw [integrable_map_equiv, ← hfun]
    rfl
  · change (∫ q, weightedOrbitFunction ω' (e δ) hω' f q ∂Measure.map eQ ν) = _
    rw [integral_map_equiv eQ]
    exact congrArg (fun g => ∫ q, g q ∂ν) hfun

/-- Pushing a compatible triple of measures for `δ` forward along `e` gives a compatible triple
for `e δ`. -/
theorem isCompatible_map [IsTopologicalGroup G] [IsTopologicalGroup G']
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']
    [MeasurableSpace (twistedCentralizer (MonoidHom.id G) δ)]
    [BorelSpace (twistedCentralizer (MonoidHom.id G) δ)]
    [MeasurableSpace (twistedCentralizer (MonoidHom.id G') (e δ))]
    [BorelSpace (twistedCentralizer (MonoidHom.id G') (e δ))]
    (μ : Measure G) (μδ : Measure (twistedCentralizer (MonoidHom.id G) δ))
    [μδ.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ)))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id G) δ) μ μδ ν) :
    letI := isMulRightInvariant_map (centralizerEquiv e δ) μδ
    IsCompatible (twistedCentralizer (MonoidHom.id G') (e δ)) (μ.map e)
      (μδ.map (centralizerEquiv e δ)) (ν.map (quotientEquiv e δ)) :=
  isCompatible_map_equiv e _ _ (centralizerEquiv e δ)
    (twistedCentralizerEquiv_apply_coe e _ _ (fun _ => rfl) δ) (quotientEquiv e δ)
    (twistedOrbitQuotientEquiv_mk e _ _ (fun _ => rfl) δ) μ μδ ν hν

end WeightedOrbitalEquiv

section Summary

open WeightedOrbitalEquiv

/-- Let `e : G ≃ₜ* G'` be an isomorphism of topological groups with Borel measurable structures,
and `δ ∈ G`. Push a compatible triple (ambient measure, right-invariant centralizer measure,
quotient measure) for the centralizer of `δ` forward along `e` and along the induced isomorphisms
of centralizers and of left coset spaces, for any Borel structures on the two coset spaces.

1. The pushed-forward triple is compatible for the centralizer of `e δ`.
2. For every character `ω'` of `G'` trivial on the centralizer of `e δ` and every `f : G' → ℂ`,
   the `ω'`-weighted orbit function of `f` at `e δ` is integrable for the pushed-forward quotient
   measure if and only if the `ω' ∘ e`-weighted orbit function of `f ∘ e` at `δ` is integrable for
   the original one, and the two weighted orbital integrals are equal. -/
def WeightedOrbitalEquivStatement : Prop :=
  ∀ {G : Type u} {G' : Type v} [Group G] [Group G']
    [TopologicalSpace G] [TopologicalSpace G'] [IsTopologicalGroup G] [IsTopologicalGroup G']
    [MeasurableSpace G] [MeasurableSpace G'] [BorelSpace G] [BorelSpace G']
    (e : G ≃ₜ* G') (δ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G') (e δ)))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G') (e δ)))]
    (μ : Measure G) (μδ : Measure (twistedCentralizer (MonoidHom.id G) δ))
    [μδ.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))),
    IsCompatible (twistedCentralizer (MonoidHom.id G) δ) μ μδ ν →
    letI := isMulRightInvariant_map (centralizerEquiv e δ) μδ
    IsCompatible (twistedCentralizer (MonoidHom.id G') (e δ)) (μ.map e)
        (μδ.map (centralizerEquiv e δ)) (ν.map (quotientEquiv e δ)) ∧
      ∀ (ω' : G' →* Circle) (hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id G') (e δ), ω' c = 1)
        (f : G' → ℂ),
        (Integrable (weightedOrbitFunction ω' (e δ) hω' f) (ν.map (quotientEquiv e δ)) ↔
          Integrable (weightedOrbitFunction (ω'.comp (e : G →* G')) δ
            (comp_eq_one_of_mem_centralizer e δ ω' hω') (f ∘ e)) ν) ∧
        weightedOrbitalIntegral ω' (e δ) hω' (ν.map (quotientEquiv e δ)) f =
          weightedOrbitalIntegral (ω'.comp (e : G →* G')) δ
            (comp_eq_one_of_mem_centralizer e δ ω' hω') ν (f ∘ e)

theorem weightedOrbitalEquiv : WeightedOrbitalEquivStatement.{u, v} := by
  intro G G' _ _ _ _ _ _ _ _ _ _ e δ _ _ _ _ μ μδ _ ν hν
  exact ⟨isCompatible_map e δ μ μδ ν hν,
    fun ω' hω' f => integrable_and_weightedOrbitalIntegral_map e δ ω' hω' ν f⟩

end Summary

end Langlands.BaseChange
