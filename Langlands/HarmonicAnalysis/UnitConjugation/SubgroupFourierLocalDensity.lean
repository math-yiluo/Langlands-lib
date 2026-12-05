import Langlands.HarmonicAnalysis.UnitConjugation.FourierLocalDensity
import Langlands.HarmonicAnalysis.UnitConjugation.PairingHaar
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityStatement

/-!
# Fourier transform and local density for distributions invariant under a subgroup of units

The additive Fourier transform of a distribution on an algebra `A` invariant under conjugation
by a subgroup `Γ` of `Aˣ` is again `Γ`-invariant when conjugation by `Γ` preserves the Haar
measure and the bicharacter (`subgroupFourierConjugation`). For a semisimple algebra over a
nonarchimedean local field of characteristic zero and an open subgroup `Γ` of finite index
containing the commutator subgroup of `Aˣ`, the local summability assertion
`LieAlgebraSubgroupFourierRegularityStatement` turns agreement of the Fourier transform of a
distribution with a `Γ`-invariant distribution of compactly generated conjugation support, on
the tests invariant under an annihilator, into a locally integrable density on the original
lattice (`exists_density_on_subgroup_of_subgroupFourierAgreement`). These are the Library's
`fourierConjugation` and `exists_density_on_subgroup_of_fourierAgreement` with invariance under
`Γ`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory _root_.Topology
open Hecke.TestFunction (pullback pullback_apply)

section Conjugation

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  [MeasurableSpace A] [BorelSpace A]
  (μ : Measure A) [μ.IsAddHaarMeasure] {e : A → A → ℂ} (he : IsSelfDualBicharacter e)

/-- If conjugation by every element of `Γ` preserves the Haar measure and the bicharacter, the
Fourier transform of a `Γ`-invariant distribution is `Γ`-invariant. -/
theorem subgroupFourierConjugation (Γ : Subgroup Aˣ) (D : Distribution A)
    (hμ : ∀ u ∈ Γ, MeasurePreserving (conjugationHomeomorph u) μ μ)
    (heInv : ∀ u ∈ Γ, ∀ x y : A,
      e (conjugationHomeomorph u x) (conjugationHomeomorph u y) = e x y)
    (hD : IsSubgroupConjugationInvariant Γ D) :
    IsSubgroupConjugationInvariant Γ ((bicharacterFourierSB μ he).dualMap D) := by
  apply (isSubgroupConjugationInvariant_iff _ _).mpr
  intro u hu g
  let a := conjugationHomeomorph u
  have hComm : bicharacterFourierSB μ he (pullback a g) =
      pullback a (bicharacterFourierSB μ he g) := by
    apply Hecke.TestFunction.ext
    intro x
    change (∫ y, e x y * g (a y) ∂μ) = ∫ y, e (a x) y * g y ∂μ
    have hPair (y : A) : e (a x) (a y) = e x y := heInv u hu x y
    calc
      _ = ∫ y, e (a x) (a y) * g (a y) ∂μ := by simp_rw [hPair]
      _ = _ := (hμ u hu).integral_comp a.toMeasurableEquiv.measurableEmbedding
          (fun y => e (a x) y * g y)
  change D (bicharacterFourierSB μ he (pullback a g)) = D (bicharacterFourierSB μ he g)
  rw [hComm]
  exact (isSubgroupConjugationInvariant_iff Γ D).mp hD u hu _

end Conjugation

end Langlands.HarmonicAnalysis.UnitConjugation

namespace Langlands.HarmonicAnalysis

open MeasureTheory Function UnitConjugation

section Algebra

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]

/-- The local Fourier step in semisimple descent for an open subgroup `Γ` of finite index of
`Aˣ` containing its commutator subgroup. If the Fourier transform of `D` agrees on the
annihilator-invariant tests with a `Γ`-invariant distribution supported in the closure of the
conjugation saturation of a compact set, the local summability assertion for `Γ` gives a
locally integrable density for `D` on the tests supported in `L`. -/
theorem exists_density_on_subgroup_of_subgroupFourierAgreement
    (hHC : LieAlgebraSubgroupFourierRegularityStatement.{u, v})
    (Γ : Subgroup Aˣ)
    (hΓo : letI := IsModuleTopology.isTopologicalRing F A; IsOpen (Γ : Set Aˣ))
    (hΓi : Γ.FiniteIndex) (hΓc : commutator Aˣ ≤ Γ)
    (ψ : UnitaryAdditiveCharacter F) {B : LinearMap.BilinForm F A} (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) (L : AddSubgroup A) {ω : Set A} (hω : IsCompact ω)
    (D S : Distribution A)
    (hS : letI := IsModuleTopology.isTopologicalRing F A; S ∈ subgroupInvariantSupportedIn Γ ω)
    (hAgree : ∀ g : SchwartzBruhat A,
      (∀ t ∈ (isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate).annihilator
        (L : Set A), ∀ x, g (x + t) = g x) →
      distributionFourier ψ hB.isSymm hB.nondegenerate μ D g = S g) :
    ∃ θ : A → ℂ, LocallyIntegrable θ μ.measure ∧ ∀ f : SchwartzBruhat A,
      support (f : A → ℂ) ⊆ L → D f = ∫ x, θ x * f x ∂μ.measure := by
  let := IsModuleTopology.isTopologicalAddGroup F A
  let := locallyCompactSpace_of_finiteDimensional F A
  let := secondCountableTopology_of_finiteDimensional F A
  let := compactOpenExhaustion_of_finiteDimensional F A
  exact fourierRestrictionDensity μ.measure
    (isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate) L D S hAgree
    (hHC F A Γ hΓo hΓi hΓc ψ B hB μ ω hω S hS)

end Algebra

end Langlands.HarmonicAnalysis
