import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.Descent
import Langlands.Representation.CuspidalSupport.RationalNormKernelPositiveGenerators

/-! # Constant-term descent of twisted orbital integrals for unramified unitary similitudes

The twisted orbital integral at an element of the scalar-extended standard Levi whose norm is
aligned with a regular semisimple element `γ` of the base Levi descends to the normalized
twisted constant term, with the inverse square root of the relative discriminant of `γ`
[Labesse, Astérisque 257 (1999), pp. 90–91]. -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The twisted orbital integral descends to the normalized twisted constant term, with the
relative discriminant evaluated at the base norm in the Levi. -/
theorem unramifiedSimilitudeTwistedConstantTermDescent
    (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) :
    UnramifiedSimilitudeTwistedConstantTermDescent D := by
  intro P γ δ φ hreg hN PL
  have he := D.base.exists_coefficientConjugation_ne D.quadratic
  have : FiniteDimensional F D.base.unitary.R := D.base.finiteDimensional_matrixAlgebra D.quadratic
  let ϖ : Fˣ := GroupScheme.SplitTorusValuation.uniformizerUnit F
  have hϖ := GroupScheme.SplitTorusValuation.tendsto_uniformizerUnit_pow_zero F
  have hyB : Tendsto (fun k : ℕ => D.base.scalar ((ϖ ^ k : Fˣ) : F)) atTop (𝓝 0) := by
    have h := (D.base.scalar_closedEmbedding.continuous.tendsto 0).comp hϖ
    rw [map_zero] at h
    refine h.congr fun k => ?_
    simp [ϖ, Units.val_pow_eq_pow_val]
  let yS : D.extension.Lˣ := Units.map (algebraMap F D.extension.L).toMonoidHom ϖ
  have hyS (j : ℕ) : D.upper.scalar ((yS ^ j : D.extension.Lˣ) : D.extension.L) =
      D.coefficientExtend (D.base.scalar ((ϖ ^ j : Fˣ) : F)) := by
    rw [D.coefficientExtend_scalar, ← map_pow]
    rfl
  have hy : Tendsto (fun j : ℕ => D.upper.scalar ((yS ^ j : D.extension.Lˣ) : D.extension.L))
      atTop (𝓝 0) := by
    have h := (D.coefficientExtend_closed.continuous.tendsto 0).comp hyB
    rw [map_zero] at h
    exact h.congr fun j => (hyS j).symm
  have hk : Continuous (algebraMap F D.extension.L) :=
    continuous_pi fun i => D.extension.continuous_componentAlgebraMap i
  refine ⟨⟨_, D.upper.normalizedConstantTerm_mem_of_schwartzBruhat PL D.action.toMonoidHom
    (fun k hk => D.action_mem_K k hk) φ⟩, rfl, D.map_twistedCentralizer_leviAction_eq P hreg hN,
    D.base.relativeDiscriminantAbs_pos P he γ hreg, ?_⟩
  intro oG oM hcent
  let xG : ({δ.val} : Set D.upper.G) := ⟨δ.val, rfl⟩
  let xM : ({δ} : Set (D.upper.standardLevi PL)) := ⟨δ, rfl⟩
  have := oG.haar xG
  have := oG.rightInvariant xG
  have := oM.haar xM
  have := oM.rightInvariant xM
  exact D.twistedOrbitalIntegral_eq_inv_sqrt_mul_normalizedConstantTerm P yS hy hk he γ δ hreg hN
    φ (oG.centralizer xG) (oG.quotient xG) (oG.compatible xG) (oM.centralizer xM)
    (oM.quotient xM) (oM.compatible xM) hcent

end Langlands.BaseChange.Unitary
