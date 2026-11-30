import Langlands.BaseChange.CharacterLocalIntegrabilityStatement
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.WeightedConcordance

/-! # The identity σ-lift in degree one -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands

universe u uV

/-- A locally integrable ordinary character gives the identity σ-lift with constant one.
This is the comparison of character-weighted orbital integrals for the trivial extension. -/
theorem isSigmaLift_self_of_characterLocalIntegrability
    (hchar : CharacterLocalIntegrabilityStatement.{u, uV})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) :
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π),
      π.IsIrreducible → ∃ A : SigmaIntertwiner (1 : F ≃ₐ[F] F) n π,
        A.toLinearMap = LinearMap.id ∧ IsSigmaLift (1 : F ≃ₐ[F] F) 1 π hπ π hπ A 1 := by
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ π hπ hI
  obtain ⟨Θ, hΘ, hloc⟩ := hchar F n π hπ hI
  have hconj (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ) (x : GeneralLinear n F) :
      Θ (x⁻¹ * γ * x) = Θ γ :=
    (hΘ.hasCharacterValue (hloc _ ((isRegularSemisimple_conj_iff x γ).mpr hγ))).unique
      ((hΘ.hasCharacterValue (hloc γ hγ)).conjugate x)
  have hnorm (δ γ : GeneralLinear n F) (ha : IsNormAssociated (1 : F ≃ₐ[F] F) 1 δ γ)
      (hγ : IsRegularSemisimple γ) (x : GeneralLinear n F) :
      Θ (x⁻¹ * δ * entrywiseAut (1 : F ≃ₐ[F] F) n x) = Θ γ := by
    obtain ⟨y, hy⟩ := ha
    have hb : baseChange F F n γ = γ := by
      apply Units.ext
      ext i j
      simp [baseChange_apply_apply]
    rw [cyclicNorm_succ, cyclicNorm_zero, pow_zero, one_mul, entrywiseAut_one_apply, hb] at hy
    have hδ : δ = y * γ * y⁻¹ := by rw [← hy]; group
    rw [entrywiseAut_one_apply, show x⁻¹ * δ * x = (y⁻¹ * x)⁻¹ * γ * (y⁻¹ * x) by
      rw [hδ]
      group]
    exact hconj γ hγ (y⁻¹ * x)
  let A : SigmaIntertwiner (1 : F ≃ₐ[F] F) n π :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ V) fun g => by
      ext x
      simp [entrywiseAut_one_apply]
  refine ⟨A, rfl, one_ne_zero, ?_⟩
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro μF _ μE _ φ f hmatch
  change twistedDistribution μE π hπ 1 φ = 1 * Character.distribution μF π hπ f
  rw [twistedDistribution_one, one_mul, (hΘ μE).2, (hΘ μF).2]
  exact concordantIntegrableIntegralEquality F F 1 1 n isCyclicAlgebra_one μF μE _ _
    ((hΘ μE).1.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport)
    ((hΘ μF).1.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport)
    (hmatch.mul_of_orbitValues Θ Θ hconj hnorm)

end Langlands.BaseChange
