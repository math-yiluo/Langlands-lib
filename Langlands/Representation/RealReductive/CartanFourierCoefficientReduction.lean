import Langlands.Representation.RealReductive.BasicTemperedRegularCharacterSum
import Langlands.Representation.RealReductive.CartanCentralLeviOccurrence
import Langlands.Representation.RealReductive.CartanFourierCoefficientRankOneStatement
import Langlands.Representation.RealReductive.CartanFourierTransferData
import Langlands.Representation.RealReductive.CartanFullLeviOccurrence
import Langlands.Representation.RealReductive.CartanInducedFourierPairing
import Langlands.Representation.RealReductive.CartanSplitParameter
import Langlands.Representation.RealReductive.CartanWeylExpansionAtCoefficient
import Langlands.Representation.RealReductive.InducedCartanCharacterRankOneStatement
import Langlands.Representation.RealReductive.InvariantIntegralExtensionRankOneStatement
import Langlands.Representation.RealReductive.LanglandsDecompositionStatement
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesInducingCharacter
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Reduction of the Cartan Fourier coefficient formula to inducing data -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Classical MeasureTheory MeasureTheory.Measure Langlands.Archimedean Langlands.QuotientIntegration
open scoped BigOperators

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

/-- Localize the Fourier coefficient to the inducing Cartan and decompose the
induced pairing using the tempered summands. The occurrence and expansion
inputs give the discrete-series numerator on the compact Levi Cartan. -/
theorem cartanFourierCoefficient_of_leviCharacterData
    (hLevi : LanglandsDecompositionStatement.{u, v})
    (hBasic : letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      letI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{u, v, w} R)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, max v w})
    (hWeight : TemperedCharacterWeightIntegrableStatement.{u, v, w} R)
    (hWeightSum : TemperedCharacterWeightIntegrableStatement.{u, v, max v w} R)
    (hInd : InducedCartanCharacterStatement.{u, v, w} R)
    (hExt : R.IsConnectedRealPoints →
      ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∀ Φ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 Φ →
      ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
        (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
        (q : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
        IsCompatible (R.cartanSubgroup 𝔥) μ μH q →
        ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
          (∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥' →
            R.splitRank 𝔥 < R.splitRank 𝔥' →
            ∀ (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure]
              [IsMulRightInvariant μH'] (q' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
              IsCompatible (R.cartanSubgroup 𝔥') μ μH' q' →
              ∀ h : R.cartanSubgroup 𝔥', R.weylDiscriminant ((h : R.zeroGroup) : G) ≠ 0 →
                cartanOrbitalIntegral 𝔥' q' (h : R.zeroGroup) f = 0) →
          ∃ E : R.rhoCover 𝔥 Φ → ℂ,
            R.IsRhoCoverSmoothOn 𝔥 Φ Set.univ E ∧
            (∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, E x = R.invariantIntegral 𝔥 Φ q f x) ∧
            (∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
              R.rhoCoverSchwartzSeminorm 𝔥 Φ Set.univ word r E < ⊤) ∧
            (HasCompactSupport f → HasCompactSupport E))
    (hOccurrence : R.IsConnectedRealPoints →
      ∀ (P : ParabolicPair R) (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (h𝔥 : R.IsThetaStableCartan 𝔥)
        (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
        (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsCartanPositiveSystem 𝔥 Φ →
      let 𝔟 := P.zeroLeviCartan zeroLeviLieAlgebra 𝔥
      let Ψ := P.zeroLeviPositiveSystem zeroLeviLieAlgebra h𝔥 hSplit Φ
      ∀ (ψ : P.zeroLevi.rhoCover 𝔟 Ψ →* ℂˣ), P.zeroLevi.IsGenuineRhoCoverCharacter 𝔟 Ψ ψ →
        ¬ P.zeroLevi.HasNegativeImaginaryStabilizer 𝔟 Ψ ψ →
        P.HasZeroLeviCharacterData.{u, v, w} h𝔥 hSplit zeroLeviLieAlgebra ψ) :
    CartanFourierCoefficientStatement.{u, v, w} R := by
  intro hR d μ hμ χ hχ
  let := hμ
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  let : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  let hInner := connectedRealPointsInnerType 𝔸 G R hR
  refine ⟨fun τ Θ hIrr hTemp hs hΘ f hf =>
    integrable_schwartz_mul_temperedCharacter hR hWeight d μ χ τ Θ hIrr hTemp hs hΘ hf, ?_⟩
  intro 𝔥 h𝔥 Φ hΦ μH hμH hRight q hComp
  let := hμH
  let := hRight
  let : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
  let : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
  intro μCover hμCover
  let : μCover.IsHaarMeasure := hμCover
  let ΦI := Φ.filter (R.IsImaginaryCartanRoot 𝔥)
  let continuousExtension := fun F hF =>
    R.continuous_of_isRhoCoverSmoothOn hR h𝔥.1 Φ F hF
  suffices hIntF : _ by
    refine ⟨hIntF, ?_⟩
    intro η hη hUnit
    refine ⟨fun hEven f F ⟨_, _, hF, hFreg⟩ => R.smoothInvariantIntegral_even_coefficient_eq_zero
      hR h𝔥 hΦ q f F hF hFreg η hη hEven μCover, ?_⟩
    intro hGenuine
    obtain ⟨P, Φ₀, ηI, hP, hSplit, hΦ₀, hI, ⟨X, hX, hAdapt⟩, hηI, hUnitI, hTransfer⟩ :=
      R.exists_cartanFourierTransferData h𝔥 hΦ hGenuine hUnit
    have hSplitMem := R.mem_splitPart_iff_of_eq_cartanSplitPart hSplit
    refine ⟨P, Φ₀, ηI, hP, hSplitMem, hΦ₀, hI, ⟨X, hX, hAdapt⟩, hηI, hUnitI, hTransfer, ?_, ?_⟩
    · intro hNeg f F ⟨_, _, hF, hFreg⟩
      exact R.smoothInvariantIntegral_negativeStabilizer_coefficient_eq_zero hR h𝔥 hΦ hΦ₀ hI
        ⟨X, hAdapt⟩ μ μH q hComp f F hF hFreg hGenuine hTransfer hNeg μCover
    intro hNoNeg
    let 𝔟 := P.zeroLeviCartan zeroLeviLieAlgebra 𝔥
    have hb := P.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra h𝔥 hSplit
    let Ψ := P.zeroLeviPositiveSystem zeroLeviLieAlgebra h𝔥 hSplit Φ
    have hΨ := P.zeroLeviPositiveSystem_isCartanPositiveSystem zeroLeviLieAlgebra h𝔥 hSplit hΦ
    have hM := P.zeroLevi_isInnerType_of_leviGroup (hLevi 𝔸 G R P hInner).2.2.1
    obtain ⟨e, he⟩ := P.exists_zeroLeviCartanRhoCover_equiv zeroLeviLieAlgebra h𝔥 hSplit Φ
    let ψ := ηI⁻¹.comp ((R.rhoCoverCompactPart 𝔥 ΦI).subtype.comp e.toMulEquiv.toMonoidHom)
    have hψ := P.isGenuineRhoCoverCharacter_zeroLevi zeroLeviLieAlgebra h𝔥 hSplit e he hηI
    have hNoψ : ¬ P.zeroLevi.HasNegativeImaginaryStabilizer 𝔟 Ψ ψ := fun hNeg =>
      hNoNeg (P.hasNegativeImaginaryStabilizer_of_zeroLevi zeroLeviLieAlgebra hR h𝔥 hSplit
        hM hΦ e he hNeg)
    obtain ⟨δ, μM, χM, Θδ, hδ, hμM, hχM, hsM, hΘδ, ⟨b, hbne, hc⟩, ψ₀, c, hψ₀, hExp⟩ :=
      hOccurrence hR P 𝔥 h𝔥 hSplit Φ hΦ ψ hψ hNoψ
    let := hμM
    have hCompact := P.hasCompactCartanCoefficient_of_coefficient zeroLeviLieAlgebra h𝔥 hSplit Φ
      hΦ e he hbne hc
    have hInv : Continuous (ηI⁻¹ : R.rhoCover 𝔥 ΦI →* ℂˣ) := hηI.1.inv
    have : Finite (P.zeroLevi.cartanWeylGroup 𝔟) :=
      P.zeroLevi.finite_cartanWeylGroup_of_thetaStable hM hb.isThetaStableCartan
    let := Fintype.ofFinite (P.zeroLevi.cartanWeylGroup 𝔟)
    have hDense := P.dense_zeroLeviCoverRegularSet zeroLeviLieAlgebra hR h𝔥 hSplit (Φ := Φ)
    obtain ⟨a, ha, n, hExpansion⟩ := P.zeroLevi.exists_weylSum_at_nonzero_coefficient hM
      hb.isThetaStableCartan hΨ hDense hψ₀.1 hψ.1 hExp hbne hc
    obtain ⟨ν, ⟨lam, hDiff, hMatch⟩, hν, hCentral⟩ := P.exists_cartanSplitParameter hR h𝔥
      hSplitMem (fun α hα => (hΦ.1 α).mpr (Or.inl (Finset.mem_filter.mp hα).1)) hInv
      (fun x => by simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hUnitI x, inv_one])
      χ⁻¹ hχ.inv
    have hData : P.IsBasicData δ ν := ⟨hP, hδ⟩
    have hs := P.hasSplitCharacter_normalizedInduction_of_exponent hInner δ ν χ⁻¹ hCentral
    obtain ⟨m, τ, j, Θ, hIntertwine, hOrth, hRange, hSummand, hSum⟩ :=
      P.exists_temperedRegularCharacterSum hR hBasic hHC δ ν hData hν χ hχ μ hs
    obtain ⟨b, _, hCoefficient⟩ :=
      P.exists_fourierCoefficient_eq_mul_integral_inducedRegularCharacter zeroLeviLieAlgebra
        hR h𝔥 hSplit hM hΦ hΦ₀ hI hAdapt hInd hData hΘδ hχ hs μ hSum μH q hComp hGenuine hUnit
        hTransfer hDiff hMatch e he Finset.univ Finset.univ_nonempty n ha hExpansion μCover
    refine ⟨δ, ν, μM, χM, Θδ, hData, hμM, hχM, hsM, hΘδ, hCompact, ⟨lam, hDiff, hMatch⟩,
      hs, m, τ, j, Θ, fun _ => b, hIntertwine, hOrth, hRange, hSummand, ?_⟩
    intro f F ⟨hf, hhigher, hF, hFreg⟩
    obtain ⟨hInt, hTermSum⟩ :=
      integral_schwartz_mul_temperedCharacterSum hR hWeightSum d μ hSummand hf
    change (∫ x, F x * (↑((η x)⁻¹) : ℂ) ∂μCover) = ∑ i, b * (∫ g, f g * Θ i g ∂μ)
    rw [hCoefficient f F hInt hhigher (continuousExtension F hF) (hIntF f F ⟨hf, hhigher, hF, hFreg⟩)
      hFreg, hTermSum, Finset.mul_sum]
  intro f F ⟨hf, hhigher, hF, hFreg⟩
  obtain ⟨E, hE, hEreg, hDecay, _⟩ := hExt hR 𝔥 h𝔥 Φ hΦ d μ μH q hComp f hf hhigher
  exact R.integrable_of_rhoCover_regular_eq hR h𝔥 hΦ (continuousExtension E hE)
    (continuousExtension F hF) (fun x hx => (hEreg x hx).trans (hFreg x hx).symm)
    (hDecay []) μCover

/-- In split rank at most one, the noncentral terms follow from the elliptic
character theorems on the attached Levi. Only occurrence for the parabolic
with central split part is needed separately. -/
theorem cartanFourierCoefficientRankOne_of_centralLeviCharacterData
    (hLevi : LanglandsDecompositionStatement.{u, v})
    (hBasic : letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      letI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{u, v, w} R)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, max v w})
    (hWeight : TemperedCharacterWeightIntegrableStatement.{u, v, w} R)
    (hWeightSum : TemperedCharacterWeightIntegrableStatement.{u, v, max v w} R)
    (hInd : InducedCartanCharacterRankOneStatement.{u, v, w} R)
    (hExt : InvariantIntegralExtensionRankOneStatement.{u, v})
    (hCentralizer : HullTorusCentralizerStatement.{u, v})
    (hExpansion : ∀ P : ParabolicPair R, DiscreteSeriesCartanExpansionRankOneStatement.{u, v, w}
      P.leviGroup)
    (hOccurrence : ∀ P : ParabolicPair R, DiscreteSeriesCartanOccurrenceRankOneStatement.{u, v, w}
      P.leviGroup)
    (hCentral : R.HasSplitRankAtMostOne → R.IsConnectedRealPoints →
      ∀ (P : ParabolicPair R), R.lieSplitComponent = P.splitLiePart.toSubmodule →
      ∀ (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (h𝔥 : R.IsThetaStableCartan 𝔥)
        (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
        (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsCartanPositiveSystem 𝔥 Φ →
      let 𝔟 := P.zeroLeviCartan zeroLeviLieAlgebra 𝔥
      let Ψ := P.zeroLeviPositiveSystem zeroLeviLieAlgebra h𝔥 hSplit Φ
      ∀ (ψ : P.zeroLevi.rhoCover 𝔟 Ψ →* ℂˣ), P.zeroLevi.IsGenuineRhoCoverCharacter 𝔟 Ψ ψ →
        ¬ P.zeroLevi.HasNegativeImaginaryStabilizer 𝔟 Ψ ψ →
        P.HasZeroLeviCharacterData.{u, v, w} h𝔥 hSplit zeroLeviLieAlgebra ψ) :
    CartanFourierCoefficientRankOneStatement.{u, v, w} R := by
  intro hRank
  refine cartanFourierCoefficient_of_leviCharacterData hLevi hBasic hHC hWeight hWeightSum
    (hInd hRank) (fun hR => hExt 𝔸 G R hR hRank) ?_
  intro hR P 𝔥 h𝔥 hSplit Φ hΦ 𝔟 Ψ ψ hψ hNo
  rcases P.lieSplitComponent_le_splitLiePart.eq_or_lt with hEq | hLt
  · exact hCentral hRank hR P hEq 𝔥 h𝔥 hSplit Φ hΦ ψ hψ hNo
  · let : LocallyCompactSpace P.leviGroup.zeroGroup := P.leviGroup.locallyCompactSpace_zeroGroup
    let μ : Measure P.leviGroup.zeroGroup := haar
    exact P.hasZeroLeviCharacterData_of_noncentral_splitRankAtMostOne h𝔥 hSplit
      zeroLeviLieAlgebra hR hRank hLt hCentralizer hΦ (hExpansion P) (hOccurrence P)
      μ (by dsimp [μ]; infer_instance) ψ hψ hNo

/-- The central parabolic term comes from elliptic occurrence and expansion on the
ambient group. A limit witness must be unitary on the ambient zero group in its
given Hilbert norm. -/
theorem cartanFourierCoefficientRankOne_of_ellipticCharacterData
    (hLevi : LanglandsDecompositionStatement.{u, v})
    (hBasic : letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      letI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{u, v, w} R)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, max v w})
    (hWeight : TemperedCharacterWeightIntegrableStatement.{u, v, w} R)
    (hWeightSum : TemperedCharacterWeightIntegrableStatement.{u, v, max v w} R)
    (hInd : InducedCartanCharacterRankOneStatement.{u, v, w} R)
    (hExt : InvariantIntegralExtensionRankOneStatement.{u, v})
    (hCentralizer : HullTorusCentralizerStatement.{u, v})
    (hExpansion : ∀ P : ParabolicPair R, DiscreteSeriesCartanExpansionRankOneStatement.{u, v, w}
      P.leviGroup)
    (hOccurrence : ∀ P : ParabolicPair R, DiscreteSeriesCartanOccurrenceRankOneStatement.{u, v, w}
      P.leviGroup)
    (hAmbientExpansion : DiscreteSeriesCartanExpansionRankOneStatement.{u, v, w} R)
    (hAmbientOccurrence : R.HasSplitRankAtMostOne → ∀ hR : R.IsConnectedRealPoints,
      ∀ (𝔥 : LieSubalgebra ℝ R.lieAlgebra), R.IsEllipticCartan 𝔥 →
      ∀ (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsCartanPositiveSystem 𝔥 Φ →
      ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
      ∀ (η : R.rhoCover 𝔥 Φ →* ℂˣ), R.IsGenuineRhoCoverCharacter 𝔥 Φ η →
        ¬ R.HasNegativeImaginaryStabilizer 𝔥 Φ η →
        R.HasUnitaryRhoCoverCoefficient.{u, v, w}
          (connectedRealPointsInnerType 𝔸 G R hR) 𝔥 Φ μ η) :
    CartanFourierCoefficientRankOneStatement.{u, v, w} R := by
  refine cartanFourierCoefficientRankOne_of_centralLeviCharacterData hLevi hBasic hHC hWeight
    hWeightSum hInd hExt hCentralizer hExpansion hOccurrence ?_
  intro hRank hR P hEq 𝔥 h𝔥 hSplit Φ hΦ 𝔟 Ψ ψ hψ hNo
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  have hM := P.zeroLevi_isInnerType_of_leviGroup (hLevi 𝔸 G R P hI).2.2.1
  have hEll := P.isEllipticCartan_of_splitLiePart_eq h𝔥 hSplit hEq.symm
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let μ : Measure R.zeroGroup := haar
  have hμ : μ.IsHaarMeasure := by dsimp [μ]; infer_instance
  exact P.exists_zeroLeviCharacterData_of_centralLevi h𝔥 hSplit zeroLeviLieAlgebra
    hR hEq.symm hΦ hM (hAmbientExpansion hRank) μ hμ ψ hψ hNo
    (hAmbientOccurrence hRank hR 𝔥 hEll Φ hΦ μ hμ)

end Langlands.RealReductive
