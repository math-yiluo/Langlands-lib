import Langlands.HarmonicAnalysis.Distribution.LocallyIntegrableGluing
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierAveragingStatement
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticOrbitalAveragingComparison
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticRegularOrbitalFourierRegularityStatement
import Langlands.HarmonicAnalysis.UnitConjugation.HoweFinitenessProof

/-! # Elliptic Fourier orbital regularity from local summability of Fourier averages -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open Function MeasureTheory QuotientIntegration Set UnitConjugation
open scoped _root_.Topology

universe u v

/-- Local summability of central quotient Fourier averages implies the elliptic
case of Harish-Chandra's local summability theorem for regular orbital integrals. -/
def EllipticRegularOrbitalFourierReductionStatement : Prop :=
  EllipticFourierAveragingStatement.{u, v} → EllipticRegularOrbitalFourierRegularityStatement.{u, v}

private theorem exists_locallyIntegrableDensity_of_scaled_densities_on_compact_support
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) (D : Distribution A)
    (hD : ∀ K : Set A, IsCompact K → ∃ (m : ℝ) (θ : A → ℂ),
      0 < m ∧ LocallyIntegrable θ μ ∧ ∀ f : SchwartzBruhat A, support (f : A → ℂ) ⊆ K →
        (m : ℂ) * D f = ∫ W, θ W * f W ∂μ) :
    ∃ Θ : A → ℂ, LocallyIntegrable Θ μ ∧ ∀ f : SchwartzBruhat A,
      D f = ∫ W, Θ W * f W ∂μ := by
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
  have hLocal (y : A) : ∃ U : Set A, IsOpen U ∧ y ∈ U ∧ ∃ θ : A → ℂ,
      (∀ _ : Unit, LocallyIntegrableOn θ U μ ∧
        ∀ f : SchwartzBruhat A, Function.support (f : A → ℂ) ⊆ U →
          D f = ∫ W, f W * θ W ∂μ) ∧
      ∀ W ∈ U ∩ (∅ : Set A), ∀ᶠ z in 𝓝 W, θ z = θ W := by
    obtain ⟨L, hLc, hLo, hyL⟩ := CompactOpenExhaustion.exists_superset ({y} : Set A) isCompact_singleton
    obtain ⟨m, θ, hm, hθi, hθ⟩ := hD L hLc
    let θ' : A → ℂ := (m : ℂ)⁻¹ • θ
    have hθ'i : LocallyIntegrable θ' μ := hθi.smul _
    refine ⟨L, hLo, hyL rfl, θ', fun _ => ⟨hθ'i.locallyIntegrableOn _, ?_⟩,
      fun W hW => (Set.notMem_empty W hW.2).elim⟩
    intro f hf
    have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    calc
      D f = (m : ℂ)⁻¹ * ((m : ℂ) * D f) := by
        rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
      _ = (m : ℂ)⁻¹ * ∫ W, θ W * f W ∂μ := by rw [hθ f hf]
      _ = ∫ W, f W * θ' W ∂μ := by
        rw [← integral_const_mul]
        congr 1
        funext W
        change (m : ℂ)⁻¹ * (θ W * f W) = f W * ((m : ℂ)⁻¹ * θ W)
        ring
  obtain ⟨Θ, hΘ, _⟩ := Distribution.exists_locallyIntegrableDensity_of_locally A
    (fun _ : Unit => μ) (fun _ : Unit => D) ∅ hLocal
  refine ⟨Θ, (hΘ ()).1, fun f => ?_⟩
  rw [(hΘ ()).2 f]
  congr 1
  funext W
  exact mul_comm _ _

theorem ellipticRegularOrbitalFourierReduction :
    EllipticRegularOrbitalFourierReductionStatement.{u, v} := by
  intro hAvg F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro ψ B hB μ x hx hEll _ _ μG _ μH _ _ ν hν hconv
  let QZ := Aˣ ⧸ Subgroup.center Aˣ
  let : MeasurableSpace QZ := borel QZ
  have : BorelSpace QZ := ⟨rfl⟩
  obtain ⟨ρ, hρ, hCompare⟩ := ellipticOrbitalAveragingComparison lieAlgebraHoweFiniteness
    F A ψ B hB μ x hx hEll μG μH ν hν hconv
  let : ρ.IsHaarMeasure := hρ
  apply exists_locallyIntegrableDensity_of_scaled_densities_on_compact_support F A
  intro K hK
  obtain ⟨g, m, hm, hg, hEq⟩ := hCompare K hK
  obtain ⟨_, θ, hθi, hθ⟩ := hAvg F A ρ ψ B hB μ x hx hEll g hg
  exact ⟨m, θ, hm, hθi, fun f hf => (hEq f hf).symm.trans (hθ f)⟩

/-- Conditional on subgroup Howe finiteness, regular elliptic subgroup
orbital Fourier transforms have locally integrable densities. -/
def SubgroupEllipticRegularOrbitalFourierRegularityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (Γ : Subgroup Aˣ) [Γ.Normal], IsOpen (Γ : Set Aˣ) →
    (∀ (ω : Set A), IsCompact ω → ∀ (L : AddSubgroup A), IsOpen (L : Set A) →
      FiniteDimensional ℂ ((subgroupInvariantSupportedIn Γ ω).map (restrictToLatticeTests L))) →
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A), ∀ X ∈ regularSet F A, IsEllipticElement X →
      ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
        [BorelSpace (LeftQuotient (conjugationCentralizer X))]
        (μG : Measure Aˣ) [μG.IsHaarMeasure]
        (μH : Measure (conjugationCentralizer X)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        (ν : Measure (LeftQuotient (conjugationCentralizer X))),
        IsCompatible (conjugationCentralizer X) μG μH ν →
        ∀ hconv : OrbitalIntegralConverges X ν,
          ∃ Θ : A → ℂ, LocallyIntegrable Θ μ.measure ∧
            ∀ f : SchwartzBruhat A,
              distributionFourier ψ hB.isSymm hB.nondegenerate μ (subgroupOrbitalDistribution X Γ ν hconv) f =
                ∫ Y, Θ Y * f Y ∂μ.measure

theorem subgroupEllipticRegularOrbitalFourierReduction (hAvg : EllipticFourierWeightedAveragingStatement.{u, v}) :
    SubgroupEllipticRegularOrbitalFourierRegularityStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro Γ _ hΓ hHowe ψ B hB μ x hx hEll _ _ μG _ μH _ _ ν hν hconv
  let QZ := Aˣ ⧸ Subgroup.center Aˣ
  let : MeasurableSpace QZ := borel QZ
  have : BorelSpace QZ := ⟨rfl⟩
  obtain ⟨ρ, W, hρ, _, hW, hWNorm, hWShift, hCompare⟩ :=
    subgroupEllipticOrbitalAveragingComparison F A Γ hΓ hHowe ψ B hB μ x hx hEll μG μH ν hν hconv
  let : ρ.IsHaarMeasure := hρ
  apply exists_locallyIntegrableDensity_of_scaled_densities_on_compact_support F A
  intro K hK
  obtain ⟨g, m, hm, hg, hEq⟩ := hCompare K hK
  obtain ⟨_, θ, hθi, hθ⟩ :=
    hAvg F A ρ W hW hWNorm Γ hΓ Γ.one_mem hWShift ψ B hB μ x hx hEll g hg
  exact ⟨m, θ, hm, hθi, fun f hf => (hEq f hf).symm.trans (hθ f)⟩

end Langlands.HarmonicAnalysis
