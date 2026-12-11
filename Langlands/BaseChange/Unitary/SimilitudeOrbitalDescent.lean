import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.Descent
import Langlands.Representation.CuspidalSupport.RationalNormKernelPositiveGenerators

/-! # Constant-term descent of regular orbital integrals for unramified unitary similitudes

The ordinary orbital integral at an element of a standard Levi that is regular semisimple in
the similitude group descends to the normalized constant term, with the inverse square root
of the relative discriminant [Labesse, Astérisque 257 (1999), pp. 90–91]. -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The ordinary orbital integral of an ambient-regular element of a standard Levi descends to
the normalized constant term with the inverse square root of the relative discriminant. -/
theorem unramifiedSimilitudeConstantTermDescent
    (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) :
    UnramifiedSimilitudeConstantTermDescent D := by
  intro P γ f hreg
  have he := D.base.exists_coefficientConjugation_ne D.quadratic
  have : FiniteDimensional F D.base.unitary.R := D.base.finiteDimensional_matrixAlgebra D.quadratic
  let ϖ : Fˣ := GroupScheme.SplitTorusValuation.uniformizerUnit F
  have hϖ := GroupScheme.SplitTorusValuation.tendsto_uniformizerUnit_pow_zero F
  have hy : Tendsto (fun k : ℕ => D.base.scalar ((ϖ ^ k : Fˣ) : F)) atTop (𝓝 0) := by
    have h := (D.base.scalar_closedEmbedding.continuous.tendsto 0).comp hϖ
    rw [map_zero] at h
    refine h.congr fun k => ?_
    simp [ϖ, Units.val_pow_eq_pow_val]
  refine ⟨⟨_, D.base.normalizedConstantTerm_mem_of_schwartzBruhat P (MonoidHom.id D.base.G)
    (fun k hk => hk) f⟩, rfl, D.base.map_twistedCentralizer_eq P γ hreg,
    D.base.relativeDiscriminantAbs_pos P he γ hreg, ?_⟩
  intro oG oM hcent
  let xG : ({γ.val} : Set D.base.G) := ⟨γ.val, rfl⟩
  let xM : ({γ} : Set (D.base.standardLevi P)) := ⟨γ, rfl⟩
  have := oG.haar xG
  have := oG.rightInvariant xG
  have := oM.haar xM
  have := oM.rightInvariant xM
  exact D.base.orbitalIntegral_eq_inv_sqrt_mul_normalizedConstantTerm P ϖ hy he γ hreg f
    (oG.centralizer xG) (oG.quotient xG) (oG.compatible xG) (oM.centralizer xM)
    (oM.quotient xM) (oM.compatible xM) hcent

end Langlands.BaseChange.Unitary
