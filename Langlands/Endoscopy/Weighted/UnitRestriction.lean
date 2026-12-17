import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.Endoscopy.ActionOrbital

/-! # Restriction of the twisted unit integral to a connected centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration MulAction Topology

universe u v w l

/-- Restrict the character times the weight along the subgroup map and
descend by the stabilizer on the smaller side. -/
def restrictedWeight {G : Type u} {D : Type w} [Group G] [Group D] (j : D →* G)
    {S : Subgroup G} {T : Subgroup D} (hS : S = T.map j)
    (ω : G →* ℂˣ) (hω : ∀ s : S, ω s = 1)
    (v : G → ℂ) (hv : ∀ s : S, ∀ g, v (s.val * g) = v g) : LeftQuotient T → ℂ :=
  descend T (fun d => (ω (j d) : ℂ) * v (j d)) (by
    intro t d
    have ht : j t ∈ S := hS.symm ▸ Subgroup.mem_map_of_mem j t.property
    rw [map_mul, map_mul, hω ⟨j t, ht⟩, one_mul, hv ⟨j t, ht⟩])

/-- The integral in §4.4 (2) restricts to (3) with coefficient one,
with the common discriminant and component factors omitted. -/
def UnitRestrictionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G]
    {D : Type w} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [MeasurableSpace D] [BorelSpace D] [T2Space D] [LocallyCompactSpace D]
    [SecondCountableTopology D]
    {Y : Type v} (B : TwistedSpace G Y) (U : TwistedUnit B) (δ : Y)
    (j : D →* G), IsClosedEmbedding j →
    ∀ {L : Type l} [MulAction D L] (X : L) (k : Set L)
      (S : Subgroup G) (hδ : S ≤ B.centralizer δ) (hS : S = (stabilizer D X).map j)
      [MeasurableSpace S] [BorelSpace S]
      [MeasurableSpace (stabilizer D X)] [BorelSpace (stabilizer D X)]
      [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
      [MeasurableSpace (LeftQuotient (stabilizer D X))]
      [BorelSpace (LeftQuotient (stabilizer D X))]
      (dg : Measure G) (ds : Measure S) [ds.IsMulRightInvariant]
      (ν : Measure (LeftQuotient S)), UnitQuotientMeasures B U S dg ds ν →
      IsClosed (stabilizer D X : Set D) →
      ∀ (dd : Measure D) [dd.IsHaarMeasure]
        (dt : Measure (stabilizer D X)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
        (ν' : Measure (LeftQuotient (stabilizer D X))),
        IsCompatible (stabilizer D X) dd dt ν' → dd (U.K.comap j : Set D) = 1 →
        ds.map Subtype.val = dt.map (fun t : stabilizer D X => j t) →
        ∀ (ω : G →* ℂˣ) (hω : ∀ s : S, ω s = 1)
          (v : G → ℂ) (hv : ∀ s : S, ∀ g, v (s.val * g) = v g),
          (∀ κ ∈ U.K, ω κ = 1) → (∀ g, ∀ κ ∈ U.K, v (g * κ) = v g) →
          (∀ g, U.test B (B.conj g δ) ≠ 0 → ∃ d : D, ∃ κ ∈ U.K, g = j d * κ) →
          (∀ d, U.test B (B.conj (j d) δ) = k.indicator (fun _ => (1 : ℂ)) (d⁻¹ • X)) →
          Measurable (fun g => U.test B (B.conj g δ) * (ω g : ℂ) * v g) →
          Integrable (twistedIntegrand B δ S hδ ω hω (U.test B) v hv) ν →
          (∫ q, twistedIntegrand B δ S hδ ω hω (U.test B) v hv q ∂ν) =
            ∫ q, ActionOrbital.orbitFunction D X (k.indicator (fun _ => (1 : ℂ))) q *
              restrictedWeight j hS ω hω v hv q ∂ν'

end Langlands.Endoscopy.Weighted
