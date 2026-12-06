import Langlands.HarmonicAnalysis.UnitConjugation.FourierStabilityFromOffCone
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupDensityOffCentralNilpotentStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalFourierDescent
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalVanishingTransport

/-! # Fourier stability of regular subgroup orbital vanishing -/

namespace Langlands.HarmonicAnalysis

open MeasureTheory Module QuotientIntegration UnitConjugation Hecke.TestFunction

universe u v

/-- Fourier transform for an invariant pairing preserves subgroup conjugation invariance. -/
theorem distributionFourier_isSubgroupConjugationInvariant
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
    [MeasurableSpace A] [BorelSpace A] (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F A} (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    {Γ : Subgroup Aˣ} {T : Distribution A} (hT : IsSubgroupConjugationInvariant Γ T) :
    IsSubgroupConjugationInvariant Γ (distributionFourier ψ hB.isSymm hB.nondegenerate μ T) := by
  rw [isSubgroupConjugationInvariant_iff] at hT ⊢
  intro g hg f
  change T (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ
    (pullback (conjugationHomeomorph g) f)) = _
  have he : (conjugationHomeomorph g⁻¹).symm = conjugationHomeomorph g := by
    ext y
    rw [conjugationHomeomorph_symm, inv_inv]
  have h := pairingFourierSB_pullback_conjugation ψ hB μ g⁻¹ f
  rw [he] at h
  rw [h]
  exact hT g hg _

/-- Local summability and the off-cone density step give Fourier stability of regular
subgroup orbital vanishing in noncommutative semisimple algebras. -/
def SubgroupFourierStabilityFromOffConeStatement : Prop :=
  LieAlgebraSubgroupDensityOffCentralNilpotentStatement.{u, v} →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
      Subalgebra.center F A ≠ ⊤ →
      (∀ X ∈ regularSet F A, SubgroupOrbitalFourierRegularityAt F A X) →
      (∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
        finrank F B < finrank F A → SubgroupRegularOrbitalDensityFor F (A := B)) →
      ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
        [MeasurableSpace Aˣ] [BorelSpace Aˣ],
        haveI := IsModuleTopology.isTopologicalRing F A
        ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
          ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
            (μ : AdditiveHaarMeasure A) (f : SchwartzBruhat A),
            RegularSubgroupOrbitalVanishing F Γ f →
              RegularSubgroupOrbitalVanishing F Γ (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f)

theorem subgroupFourierStabilityFromOffCone : SubgroupFourierStabilityFromOffConeStatement.{u, v} := by
  intro hOff F _ _ _ _ _ A _ _ _ _ hA hReg ih _ _ _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  intro Γ hΓ hfin hcomm ψ B hB μ f hf X hX _ _ μG _ μH _ _ ν hν hconv
  let : Γ.Normal := Subgroup.Normal.of_commutator_le Aˣ hcomm
  obtain ⟨Θ, hΘ, hRep⟩ := hReg X hX Γ hΓ hfin hcomm ψ B hB μ μG μH ν hν hconv
  let T := distributionFourier ψ hB.isSymm hB.nondegenerate μ
    (subgroupOrbitalDistribution X Γ ν hconv)
  have hT : IsSubgroupConjugationInvariant Γ T :=
    distributionFourier_isSubgroupConjugationInvariant ψ hB μ
      (subgroupOrbitalDistribution_isSubgroupConjugationInvariant X Γ hΓ ν hconv
        (fun g _ => hν.right_invariant g))
  exact annihilates_of_locallyIntegrable_of_offCentralNilpotent hA (RegularSubgroupOrbitalVanishing F Γ)
    (fun hV hInv _ hg => hg.clopenCutoff hΓ hV (fun g _ => hInv g)) μ.measure T
    (fun g hg hzero => hOff F A ih Γ hΓ hfin hcomm g hg hzero T hT) Θ hΘ hRep f hf

end Langlands.HarmonicAnalysis
