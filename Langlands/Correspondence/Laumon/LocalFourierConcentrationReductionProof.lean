import Langlands.Correspondence.Laumon.LocalFourierConcentrationPhases

/-!
# Proof of the reduction of Laumon's Proposition (2.4.2.2)

The local system is the one of the chart comparison for the phase `(0,∞')`. For each phase and
each lisse input, a global representative and the chart comparison give an invertible
equivariant comparison of the pulled-back global vanishing cycles with the shifted local
vanishing cycles, and the global facts of `LocalFourierConcentrationPhases` give the hypotheses of
`isLocalFourierConcentrated_of_globalStalk`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 400000 in
/-- **Laumon, Proposition (2.4.2.2), from its inputs.** -/
theorem localFourierConcentrationReduction : LocalFourierConcentrationReductionStatement.{u} := by
  intro hC hF hS hA hR k _ _ ℓ _ _ ψ hψ
  obtain ⟨-, -, S₀, -, -, -⟩ := hC k ℓ ψ .zeroInfinity
  refine ⟨S₀, fun φ V => ?_⟩
  obtain ⟨K, hperv, hlisse, ⟨e⟩⟩ := hR k ℓ φ V
  obtain ⟨-, Sg, T, bc, hSg, hK⟩ := hC k ℓ ψ φ
  obtain ⟨t, -, hθ⟩ := hK K
  obtain ⟨θ, -, hiso, heq⟩ := hθ V e
  obtain ⟨hFdeg, SF, TF, -, -, tF, hFcomp⟩ := hF k ℓ ψ k (0 : k)
  obtain ⟨hSdeg, SS, -, hSst⟩ := hS k ℓ ψ hψ
  exact isLocalFourierConcentrated_of_globalStalk ℓ ψ φ S₀ Sg T K V _ hiso heq
    (isZero_localFourierGlobalVanishingCycles_puncturedSpecial ℓ ψ φ K
      ((hSst K).2.1 (gmOpen k) hlisse).1 (hFcomp K).1)
    (boundedConstructible_localFourierGlobalStalk ℓ ψ φ K)
    (isZero_localFourierGlobalStalkCohomology ℓ ψ φ K (hSdeg K hperv).2 (hFdeg K hperv).1)
    (isContinuousFiniteModelStalk_localFourierGlobalStalk ℓ ψ hA φ Sg hSg K
      (isZero_localFourierGlobalKernel_specialStalk ℓ ψ φ K))

end Langlands.Henniart.Laumon
