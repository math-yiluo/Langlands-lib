import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitalProduct

/-! # A common product reference for orbital integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.Unitary

open MeasureTheory _root_.Topology Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal

variable {A B R : Type*} [Group A] [Group B] [Group R]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace R]
  [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup R]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace R] [BorelSpace R]
  (e : A × B ≃ₜ* R) (α : Measure A) (β : Measure B)

/-- The product Haar normalization on a reference centralizer in given coordinates. -/
def productReference : Measure R := (α.prod β).map e

variable [SecondCountableTopology B]
  [SigmaFinite β]

/-- One positive scalar compares any supplied right Haar with the product reference. -/
theorem exists_productReference_scale [LocallyCompactSpace R] [SecondCountableTopology R]
    [α.IsHaarMeasure] [β.IsHaarMeasure] [α.IsMulRightInvariant] [β.IsMulRightInvariant]
    (ρ : Measure R) [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant] :
    ∃ q : ℝ≥0, 0 < q ∧ ρ = q • productReference e α β := by
  have : (productReference e α β).IsHaarMeasure := e.isHaarMeasure_map (α.prod β)
  have : (productReference e α β).IsMulRightInvariant := isMulRightInvariant_map e (α.prod β)
  obtain ⟨q, hq, h⟩ := exists_eq_smul_of_isMulRightInvariant (productReference e α β) ρ
  exact ⟨q, pos_of_ne_zero hq, h⟩

variable {H J G : Type*} [Group H] [Group J] [Group G]
  [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace G]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace J] [BorelSpace J]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology H] [SecondCountableTopology J]
  (D : H × J ≃ₜ* G)

omit [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup R] [SecondCountableTopology H] in
/-- A map from the reference centralizer that splits in product coordinates
transports the same scalar to the two embedded centralizer measures. -/
theorem map_smul_productReference {ρ : Measure R} {q : ℝ≥0}
    (hρ : ρ = q • productReference e α β) (u : A → H) (v : B → J) (t : R → G)
    (hu : Measurable u) (hv : Measurable v) (ht : Measurable t)
    (h : ∀ a b, t (e (a, b)) = D (u a, v b)) :
    ρ.map t = q • ((α.map u).prod (β.map v)).map D := by
  have he : Measurable (⇑e) := e.continuous.measurable
  have hD : Measurable (⇑D) := D.continuous.measurable
  have heq : t ∘ e = D ∘ Prod.map u v := funext fun p => h p.1 p.2
  rw [hρ, Measure.map_smul q ht.aemeasurable, productReference, Measure.map_map ht he,
    heq, Measure.map_prod_map _ _ hu hv, Measure.map_map hD (hu.prodMap hv)]

variable [IsTopologicalGroup H] [IsTopologicalGroup J] [IsTopologicalGroup G]
  [LocallyCompactSpace H] [LocallyCompactSpace J] [LocallyCompactSpace G]
  [T2Space H] [T2Space J] [T2Space G]
  (σ : H →* H) (τ : J →* J) (θ : G →* G)
  (hθ : ∀ p, θ (D p) = D (σ p.1, τ p.2)) (δ : G)
  {μH : Measure H} {μJ : Measure J} {μ : Measure G}
  [μH.IsHaarMeasure] [μJ.IsHaarMeasure]
  (m : OrbitalMeasuresAt σ μH (D.symm δ).1) (n : OrbitalMeasuresAt τ μJ (D.symm δ).2)
  (o : OrbitalMeasuresAt θ μ δ)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

omit [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup R] in
include hθ in
set_option maxHeartbeats 900000 in
/-- Evaluate an orbit from split transports of the common reference measure. -/
theorem smul_integral_eq_slice_of_reference {ρ : Measure R} {q : ℝ≥0}
    (hρ : ρ = q • productReference e α β) (u : A → H) (v : B → J) (t : R → G)
    (hu : Measurable u) (hv : Measurable v) (ht : Measurable t)
    (h : ∀ a b, t (e (a, b)) = D (u a, v b))
    (hσ : Continuous σ) (hτ : Continuous τ) (hc : Continuous θ)
    (hμ : μ = (μH.prod μJ).map D)
    (hm : m.centralizer.map Subtype.val = α.map u)
    (hn : n.centralizer.map Subtype.val = β.map v)
    (ho : o.centralizer.map Subtype.val = ρ.map t)
    (f : G → ℂ) (hf : Integrable (twistedOrbitFunction θ δ f) o.quotient) :
    (q : ℝ) • twistedOrbitalIntegral θ δ o.quotient f =
      twistedOrbitalIntegral τ (D.symm δ).2 n.quotient (orbitalSlice D σ δ m.quotient f) := by
  refine OrbitalMeasuresAt.smul_integral_eq_slice D σ τ θ hθ δ m n o hσ hτ hc hμ q ?_ f hf
  rw [ho, hm, hn]
  exact map_smul_productReference e α β D hρ u v t hu hv ht h

end Langlands.BaseChange.Unitary
