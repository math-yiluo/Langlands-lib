import Langlands.Ngo.Counting.IntegralModel
import Langlands.Ngo.Counting.TwistedLocusProof
import Langlands.Ngo.Counting.UnitTransversalProof

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction TwistedCoset QuotientIntegration

universe u v w t

private theorem kernel_map {H J : Type u} [Group H] [Group J]
    [TopologicalSpace H] [TopologicalSpace J] [MeasurableSpace H] [MeasurableSpace J]
    [BorelSpace H] [BorelSpace J] {P : Type w} [Group P]
    (f : H →* P) (ρ : J →* P) (E : H ≃ₜ* J) (he : ∀ a, ρ (E a) = f a)
    (dt : Measure H) (ho : IsOpen (f.ker : Set H)) (hc : IsCompact (f.ker : Set H)) :
    IsOpen (ρ.ker : Set J) ∧ IsCompact (ρ.ker : Set J) ∧
    (Measure.map E dt).real (ρ.ker : Set J) = dt.real (f.ker : Set H) := by
  have hv : E ⁻¹' (ρ.ker : Set J) = (f.ker : Set H) := by
    ext a
    change ρ (E a) = 1 ↔ f a = 1
    rw [he]
  have hi : E '' (f.ker : Set H) = (ρ.ker : Set J) := by
    rw [← hv, Set.image_preimage_eq _ E.surjective]
  have hopen : IsOpen (ρ.ker : Set J) := hi ▸ E.toHomeomorph.isOpenMap _ ho
  refine ⟨hopen, hi ▸ hc.image E.continuous, ?_⟩
  unfold Measure.real
  have hm : Measurable (E : H → J) := E.continuous.measurable
  rw [Measure.map_apply hm hopen.measurableSet, hv]

/-- The transporter yields a rational coset model with the original kernel volume. -/
theorem integralModel : IntegralModelStatement.{u,v,w,t} := by
  intro G _ σ K hK hLang X _ x U hU P _ s φ hφ hσ hker M _ τ he _ D hD hact j hj g hg
    F H J L _ _ _ _ dg dt _ _ ho hc hJ _ hb ν E hE hν
  have hg' : j.val * σ g⁻¹ = g⁻¹ := by rw [← hg, map_inv, mul_inv_cancel_right]
  have ht := twistedLocus G σ K hK hLang X x U hU P s φ hφ hσ hker M τ D hD hact j hj g⁻¹ hg'
  rw [inv_inv] at ht
  obtain ⟨e, ρ, q, heq, hρ, hRange, _, hq⟩ := ht
  have hproj : ∀ a : H, ρ (E a) = φ (includeStabilizer σ x a) := by
    intro a
    have h : E a = e a := Subtype.ext (Subtype.ext ((hE a).trans (heq a).symm))
    exact (congrArg ρ h).trans (hρ a)
  obtain ⟨ho', hc', hv⟩ := kernel_map (φ.comp (includeStabilizer σ x)) ρ E hproj dt ho hc
  have hu : ∀ k ∈ integral σ K, ∀ y ∈ U, k • y ∈ U := fun k hk => hU k.val hk
  exact ⟨hJ, unitTransversal P M s τ he (φ j) F X (g • x) (integral σ K) U hu ρ hRange q hq,
    hb, Measure.map E dt, isMulRightInvariant_map E dt, E.isHaarMeasure_map dt, hν,
    ρ, ho', hc', hv, hRange, q, hq⟩

end Langlands.Ngo.Counting
