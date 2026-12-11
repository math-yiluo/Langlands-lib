import Langlands.Representation.RealReductive.CartanFourierCoefficientReduction
import Langlands.Representation.RealReductive.CartanFullLeviUnitaryOccurrence

/-! # Reduction of the Cartan Fourier coefficient formula to elliptic character theorems -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- On each connected full Levi, every genuine elliptic cover character without
a negative imaginary stabilizer has a nonzero coefficient with a norm-one
unitary representation witness. -/
def RealReductiveGroup.HasUnitaryEllipticOccurrenceOnLevis (R : RealReductiveGroup A G) : Prop :=
  ∀ (P : ParabolicPair R) (hL : P.leviGroup.IsConnectedRealPoints)
    (𝔟 : LieSubalgebra ℝ P.leviGroup.lieAlgebra), P.leviGroup.IsEllipticCartan 𝔟 →
    ∀ (Φ : Finset (𝔟 →ₗ[ℝ] ℂ)), P.leviGroup.IsCartanPositiveSystem 𝔟 Φ →
    ∀ (μ : Measure P.leviGroup.zeroGroup), μ.IsHaarMeasure →
    ∀ (η : P.leviGroup.rhoCover 𝔟 Φ →* ℂˣ), P.leviGroup.IsGenuineRhoCoverCharacter 𝔟 Φ η →
      ¬ P.leviGroup.HasNegativeImaginaryStabilizer 𝔟 Φ η →
      P.leviGroup.HasUnitaryRhoCoverCoefficient.{u, v, w}
        (connectedRealPointsInnerType A P.leviSubgroup P.leviGroup hL) 𝔟 Φ μ η

/-- Elliptic expansion and unitary occurrence on the attached full Levis supply
the character data in the general Cartan Fourier coefficient formula. -/
theorem cartanFourierCoefficient_of_ellipticCharacterData
    (hLevi : LanglandsDecompositionStatement.{u, v})
    (hBasic : letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      letI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{u, v, w} R)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, max v w})
    (hWeight : R.IsConnectedRealPoints → TemperedCharacterWeightIntegrableStatement.{u, v, w} R)
    (hWeightSum : R.IsConnectedRealPoints →
      TemperedCharacterWeightIntegrableStatement.{u, v, max v w} R)
    (hInd : InducedCartanCharacterStatement.{u, v, w} R)
    (hExt : InvariantIntegralExtensionStatement.{u, v})
    (hCentralizer : HullTorusCentralizerStatement.{u, v})
    (hExpansion : ∀ P : ParabolicPair R, DiscreteSeriesCartanExpansionStatement.{u, v, w} P.leviGroup)
    (hOccurrence : R.HasUnitaryEllipticOccurrenceOnLevis.{u, v, w}) :
    CartanFourierCoefficientStatement.{u, v, w} R := by
  intro hR
  refine cartanFourierCoefficient_of_leviCharacterData hLevi hBasic hHC (hWeight hR) (hWeightSum hR)
    hInd (hExt A G R) ?_ hR
  intro hConn P 𝔥 h𝔥 hSplit Φ hΦ 𝔟 Ψ ψ hψ hNo
  let : LocallyCompactSpace P.leviGroup.zeroGroup := P.leviGroup.locallyCompactSpace_zeroGroup
  let μ : Measure P.leviGroup.zeroGroup := haar
  have hμ : μ.IsHaarMeasure := by dsimp [μ]; infer_instance
  exact P.exists_zeroLeviCharacterData_of_unitaryFullLeviOccurrence h𝔥 hSplit
    zeroLeviLieAlgebra hConn hCentralizer hΦ (hExpansion P) μ hμ ψ hψ hNo
    (fun hL => hOccurrence P hL (P.leviCartan 𝔥) (P.leviCartan_isElliptic h𝔥 hSplit)
      (P.fullLeviPositiveSystem Φ)
      (P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit zeroLeviLieAlgebra hΦ) μ hμ)

end Langlands.RealReductive
