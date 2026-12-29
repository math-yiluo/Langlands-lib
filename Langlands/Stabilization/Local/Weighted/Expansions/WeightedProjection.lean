import Langlands.Stabilization.Local.Weighted.Expansions.TraceProjection
import Langlands.Stabilization.Local.Weighted.Expansions.DualInversion
import Langlands.Stabilization.Local.WeightedPadic.WeightedCharacter

/-! # Restriction of the weighted trace on a common inducing model -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory HarmonicAnalysis BaseChange Spectral WeightedPadic
open scoped Spectral

universe v

set_option maxHeartbeats 1600000 in
/-- Height coefficient comparison on the common inducing model of III.2.6.
The model supplies the pointwise compatibility of twists and the weight.
The common level, dual integral, and finite character sum are conclusions. -/
def WeightedProjectionStatement : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (A : TwistAxes Λ) [TopologicalSpace A.D] [IsTopologicalGroup A.D]
    [T2Space A.D] [LocallyCompactSpace A.D] [TotallyDisconnectedSpace A.D]
    [SecondCountableTopology A.D] [MeasurableSpace A.D] [BorelSpace A.D]
    [MeasurableSpace (PontryaginDual A.D)] [BorelSpace (PontryaginDual A.D)]
    {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [TotallyDisconnectedSpace G]
    [TotallyDisconnectedSpace H] [SecondCountableTopology G] [SecondCountableTopology H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    {θ : G ≃* G} (T : TwistExtension θ H A.D), T.Untwists → A.d = T.q T.t →
    ∀ {dg : Measure G} {dh : Measure H} {μ : Measure A.D} {ν : Measure (PontryaginDual A.D)}
      [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh.IsMulRightInvariant] [μ.IsHaarMeasure]
      [ν.IsHaarMeasure], LevelVolume T.i T.q dg dh μ → IsDualHaar μ ν →
    A.volume = μ.real (A.C : Set A.D) →
    ∀ (ho : IsOpen (A.C : Set A.D)), IsCompact (A.C : Set A.D) →
    ∀ (w : A.U → PontryaginDual A.D), Measurable w →
    (let L := (dualLevel (⟨A.C, ho⟩ : OpenSubgroup A.D) : Set (PontryaginDual A.D))
     Set.range w = L ∧ ν.restrict L = ν L • A.du.map w) →
    ∀ (x : Λ), (∀ u, A.fibrePhase u = (w u A.d : ℂ)⁻¹) →
    (∀ u, (w u A.d : ℂ)⁻¹ = phase (-x) (A.vertical u)) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (P : InducedAction Λ H V)
      (hr : ∀ t, IsAdmissible ((P.ρ t).comp T.i)) (B : RealTorus Λ → Module.End ℂ V),
    (∃ Z : OpenSubgroup (Subgroup.center H), ∀ z ∈ Z, ∀ t v, P.ρ t z.val v = v) →
    ∀ f : SchwartzBruhat H, ∃ (R : SchwartzBruhat G) (W : PontryaginDual A.D → SchwartzBruhat H),
      (∀ g, R g = f (T.j g)) ∧ (∀ ξ h, W ξ h = (ξ (T.q h) : ℂ) * f h) ∧
      let J₀ := fun q => twistedDistribution dg ((P.ρ (A.lift q)).comp T.i) (hr (A.lift q))
        ((P.ρ (A.lift q) T.t).comp ((P.origin (A.lift q)).comp (B (A.lift q)))) R
      (∀ q, Integrable (fun ξ => P.weightedCharacter dh B (A.lift q) (W ξ) * (ξ A.d : ℂ)⁻¹) ν ∧
        J₀ q = ∫ ξ, P.weightedCharacter dh B (A.lift q) (W ξ) * (ξ A.d : ℂ)⁻¹ ∂ν) ∧
      ∀ J : A.Character → RealTorus Λ → ℂ,
        (∀ χ, Integrable (fun t => phase (-x) t * J χ t) A.dt) →
        (∀ χ : A.Character, ¬ Continuous χ → J χ = 0) →
        (∀ χ : A.Character, Continuous χ → ∃ κ : PontryaginDual A.D,
          (∀ y, (κ y : ℂ) = (A.extend χ y : ℂ)) ∧
          ∀ q u, P.weightedCharacter dh B (A.lift q) (W (κ * w u)) =
            J χ (A.lift q + A.vertical u)) →
        A.Inversion x J₀ J ∧ (Function.support J).Finite ∧
        A.twisted x J₀ = A.average (A.model x J)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.WeightedProjectionStatement
