import Langlands.HarmonicAnalysis.Distribution.LocallyIntegrableGluing
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierAveragingStatement
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticOrbitalAveragingComparison
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticRegularOrbitalFourierRegularityStatement
import Langlands.HarmonicAnalysis.UnitConjugation.HoweFinitenessProof

/-! # Elliptic Fourier orbital regularity from local summability of Fourier averages -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory QuotientIntegration Set UnitConjugation
open scoped _root_.Topology

universe u v

/-- Local summability of central quotient Fourier averages implies the elliptic
case of Harish-Chandra's local summability theorem for regular orbital integrals. -/
def EllipticRegularOrbitalFourierReductionStatement : Prop :=
  EllipticFourierAveragingStatement.{u, v} → EllipticRegularOrbitalFourierRegularityStatement.{u, v}

theorem ellipticRegularOrbitalFourierReduction :
    EllipticRegularOrbitalFourierReductionStatement.{u, v} := by
  intro hAvg F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro ψ B hB μ x hx hEll _ _ μG _ μH _ _ ν hν hconv
  have := IsModuleTopology.isTopologicalAddGroup F A
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  have : NonarchimedeanAddGroup A :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨L, -, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset U hU
        exact ⟨⟨L, hLo⟩, hLU⟩ }
  have : TotallyDisconnectedSpace A := inferInstance
  let QZ := Aˣ ⧸ Subgroup.center Aˣ
  let : MeasurableSpace QZ := borel QZ
  have : BorelSpace QZ := ⟨rfl⟩
  obtain ⟨ρ, hρ, hCompare⟩ := ellipticOrbitalAveragingComparison lieAlgebraHoweFiniteness
    F A ψ B hB μ x hx hEll μG μH ν hν hconv
  let : ρ.IsHaarMeasure := hρ
  let D := distributionFourier ψ hB.isSymm hB.nondegenerate μ (orbitalDistribution x ν hconv)
  have hLocal (y : A) : ∃ U : Set A, IsOpen U ∧ y ∈ U ∧ ∃ θ : A → ℂ,
      (∀ _ : Unit, LocallyIntegrableOn θ U μ.measure ∧
        ∀ f : SchwartzBruhat A, Function.support (f : A → ℂ) ⊆ U →
          D f = ∫ W, f W * θ W ∂μ.measure) ∧
      ∀ W ∈ U ∩ (∅ : Set A), ∀ᶠ z in 𝓝 W, θ z = θ W := by
    obtain ⟨L, hLc, hLo, hyL⟩ := CompactOpenExhaustion.exists_superset ({y} : Set A) isCompact_singleton
    obtain ⟨g, m, hm, hg, hEq⟩ := hCompare L hLc
    obtain ⟨_, θ, hθi, hθ⟩ := hAvg F A ρ ψ B hB μ x hx hEll g hg
    let θ' : A → ℂ := (m : ℂ)⁻¹ • θ
    have hθ'i : LocallyIntegrable θ' μ.measure := hθi.smul _
    refine ⟨L, hLo, hyL rfl, θ', fun _ => ⟨hθ'i.locallyIntegrableOn _, ?_⟩,
      fun W hW => (Set.notMem_empty W hW.2).elim⟩
    intro f hf
    have h := (hEq f hf).symm.trans (hθ f)
    have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    calc
      D f = (m : ℂ)⁻¹ * ((m : ℂ) * D f) := by
        rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
      _ = (m : ℂ)⁻¹ * ∫ W, θ W * f W ∂μ.measure := by rw [h]
      _ = ∫ W, f W * θ' W ∂μ.measure := by
        rw [← integral_const_mul]
        congr 1
        funext W
        change (m : ℂ)⁻¹ * (θ W * f W) = f W * ((m : ℂ)⁻¹ * θ W)
        ring
  obtain ⟨Θ, hΘ, _⟩ := Distribution.exists_locallyIntegrableDensity_of_locally A
    (fun _ : Unit => μ.measure) (fun _ : Unit => D) ∅ hLocal
  refine ⟨Θ, (hΘ ()).1, fun f => ?_⟩
  rw [(hΘ ()).2 f]
  congr 1
  funext W
  exact mul_comm _ _

end Langlands.HarmonicAnalysis
