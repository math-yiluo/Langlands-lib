import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierBoundOffCenter
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicWeightedDensity
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalIntegral

/-! # The nonelliptic branch of the regular orbital Fourier bound -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Module QuotientIntegration Set _root_.Topology
open IdempotentCentralizer FourierBoundReduction FourierRegularityReduction

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The weighted bound for a regular nonelliptic orbit follows from the regular
orbital bounds in smaller semisimple algebras. -/
def NonellipticFourierBoundStatement
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A] [MeasurableSpace A]
    [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A) (x : A) : Prop :=
  RegularOrbitalBoundsBelow.{u,v} F (finrank F A) →
  x ∈ regularSet F A → ¬ IsEllipticElement x →
  ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure (conjugationCentralizer x)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer x))),
    IsCompatible (conjugationCentralizer x) μG μH ν →
    ∀ hconv : OrbitalIntegralConverges x ν,
      HasWeightedDensity μ.measure (adjointEtaWeight F) (distributionFourier ψ hB.isSymm
        hB.nondegenerate μ (orbitalDistribution x ν hconv))

set_option maxHeartbeats 1500000 in
theorem nonellipticFourierBound
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) (x : A) : NonellipticFourierBoundStatement F ψ B hB μ x := by
  intro ih hx hxEll _ _ μG _ μH _ _ νG hG hconv
  obtain ⟨e,he,heX,hnc⟩ := (not_isEllipticElement_iff x).mp hxEll
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  let M : Subalgebra F A := Subalgebra.centralizer F ({e} : Set A)
  let X : M := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).mpr heX⟩
  have hX : (X : A) ∈ regularSet F A := hx
  have hXM : X ∈ regularSet F M := mem_regularSet_centralizer he X hX
  let : IsSemisimpleRing M := isSemisimpleRing_centralizer F he
  have hDim : finrank F M < finrank F A := IdempotentCentralizer.finrank_centralizer_lt F hnc
  have : IsModuleTopology F M := isModuleTopology_submodule M.toSubmodule
  have : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  have : IsUltrametricDist A := BaseChange.finiteAlgebraNormedRing_ultrametric F A
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace M := FiniteDimensional.proper F M
  have : ProperSpace (offDiagonalCorner F e) := FiniteDimensional.proper F _
  have hvalA := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have hvalM := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := M)
  have : SecondCountableTopology Aˣ := hvalA.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Mˣ := hvalM.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace Mˣ := hvalM.locallyCompactSpace
  let : MeasurableSpace Mˣ := borel _
  have : BorelSpace Mˣ := ⟨rfl⟩
  let J := conjugationCentralizer X
  let : MeasurableSpace (LeftQuotient J) := borel _
  have : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  have hJ : IsClosed (J : Set Mˣ) := by
    have hEq : (J : Set Mˣ) = {g : Mˣ | (g : M) * X = X * (g : M)} :=
      Set.ext (mem_conjugationCentralizer_iff X)
    rw [hEq]
    exact isClosed_eq (Units.continuous_val.mul_const X) (continuous_const.mul Units.continuous_val)
  have : LocallyCompactSpace J := hJ.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology J :=
    (IsEmbedding.subtypeVal (p := fun g : Mˣ => g ∈ J)).secondCountableTopology
  have : LocallyCompactSpace (LeftQuotient J) := leftQuotient_locallyCompactSpace J
  have : SecondCountableTopology (LeftQuotient J) :=
    (leftQuotient_isOpenQuotientMap J).secondCountableTopology
  have : T2Space (LeftQuotient J) := leftQuotient_t2Space J hJ
  let μMG : Measure Mˣ := Measure.haar
  have : μMG.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure Mˣ).IsHaarMeasure
  have hBM := invariantPairing_centralizer he hB
  have : μMG.IsMulRightInvariant := pairingUnitHaarUnimodularity F M _ μMG hBM
  have : μG.IsMulRightInvariant := pairingUnitHaarUnimodularity F A B μG hB
  let E := conjugationCentralizerEquiv he X hX
  let μJ := μH.map E.symm
  have : μJ.IsHaarMeasure := E.symm.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map E.symm μH
  have hE : MeasurePreserving E μJ μH := by
    have hEm : Measurable (E : J → conjugationCentralizer (X : A)) := E.continuous.measurable
    have hEs : Measurable (E.symm : conjugationCentralizer (X : A) → J) :=
      E.symm.continuous.measurable
    refine ⟨hEm, ?_⟩
    change (μH.map E.symm).map E = μH
    rw [Measure.map_map hEm hEs,
      show (E : J → conjugationCentralizer (X : A)) ∘ E.symm = id from
        funext E.apply_symm_apply, Measure.map_id]
  obtain ⟨νM, hM⟩ := compatibleMeasureExists J hJ μMG μJ
  have : νM.Regular := hM.regular
  obtain ⟨K, hK, hfac⟩ := idempotentParabolicIwasawa F A e he
  let μK := μG.comap (K.toSubgroup.subtype : K →* Aˣ)
  have : μK.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) (f := K.toSubgroup.subtype) μG
      K.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨ν, c, hν, hc₀, hcTop, hOrbital⟩ :=
    map_parabolicOrbitalPoint F he X hX K hK hfac μG μMG μH μJ hE νG νM hG hM
  have : ν.IsAddHaarMeasure := hν
  obtain ⟨μM, hFourier⟩ := idempotentParabolicAveragedFourier e he ψ hB μ
    (K : Set Aˣ) hK μK ν
  obtain ⟨hconvM, hTerm⟩ :=
    idempotentParabolicOrbitalIntegral F X K he hK νG νM ν μK c hcTop hOrbital hconv
  have hOrbM : orbitalDistribution X νM hconvM ∈ regularOrbitals F (univ : Set M) :=
    ⟨X, hXM, mem_univ _, inferInstance, inferInstance, μMG, inferInstance,
      μJ, inferInstance, inferInstance, νM, hM, hconvM, rfl⟩
  obtain ⟨θ, hθ, hLeviDensity, hθw⟩ := ih M hDim ψ _ hBM μM univ _ hOrbM
  obtain ⟨r, hr, hDensity, hrw⟩ := idempotentParabolicWeightedDensity F he K hK
    μG μMG μ μM ν θ hfac ⟨X,hX⟩ hθ hθw
  have hc : c.toReal ≠ 0 := (ENNReal.toReal_pos hc₀ hcTop).ne'
  refine ⟨c.toReal⁻¹ • r, hr.smul _, ?_, ?_⟩
  · intro f
    let fP := parabolicConstantTerm F he ν (compactConjugationAverage (K : Set Aˣ) hK μK f)
    let fHat := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f
    have hScaled :
        c.toReal • distributionFourier ψ hB.isSymm hB.nondegenerate μ
          (orbitalDistribution (X : A) νG hconv) f = ∫ x, r x * f x ∂μ.measure := by
      rw [distributionFourier_apply]
      change c.toReal • orbitalDistribution (X : A) νG hconv fHat = _
      rw [← hTerm fHat]
      change orbitalDistribution X νM hconvM (parabolicConstantTerm F he ν
        (compactConjugationAverage (K : Set Aˣ) hK μK
          (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f))) = _
      rw [hFourier f]
      change distributionFourier ψ hBM.isSymm hBM.nondegenerate μM
        (orbitalDistribution X νM hconvM) fP = _
      exact (hLeviDensity fP).trans (hDensity f).symm
    calc
      _ = c.toReal⁻¹ • (c.toReal • distributionFourier ψ hB.isSymm hB.nondegenerate μ
          (orbitalDistribution (X : A) νG hconv) f) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c.toReal⁻¹ • ∫ x, r x * f x ∂μ.measure := congrArg (c.toReal⁻¹ • ·) hScaled
      _ = _ := by
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [] with x
        exact (smul_mul_assoc c.toReal⁻¹ (r x) (f x)).symm
  · intro L hL
    obtain ⟨C,hC⟩ := hrw L hL
    refine ⟨|c.toReal⁻¹| * C, fun y hy => ?_⟩
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC y hy) (abs_nonneg _)

end Langlands.HarmonicAnalysis.UnitConjugation
