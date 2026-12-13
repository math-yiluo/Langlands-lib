import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierBoundReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalFourierDescent
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupParabolicWeightedDensity

/-! # Weighted Fourier estimates for nonelliptic subgroup orbits -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Module QuotientIntegration Set _root_.Topology
open IdempotentCentralizer FourierBoundReduction FourierRegularityReduction

universe u v

private theorem conjugation_density
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
    [MeasurableSpace A] [BorelSpace A]
    {B : LinearMap.BilinForm F A} (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (g : Aˣ) (θ : A → ℂ) (hθ : LocallyIntegrable θ μ.measure) :
    LocallyIntegrable (θ ∘ conjugationHomeomorph g) μ.measure ∧
      ∀ f : SchwartzBruhat A,
        (∫ x, θ x * Hecke.TestFunction.pullback (conjugationHomeomorph g).symm f x ∂μ.measure) =
        ∫ x, θ (conjugationHomeomorph g x) * f x ∂μ.measure := by
  let E := conjugationHomeomorph g
  have hE := pairingHaarPreservation B μ.measure hB g
  refine ⟨(locallyIntegrable_map_homeomorph E).mp ?_, fun f => ?_⟩
  · rwa [show Measure.map E μ.measure = μ.measure from hE.map_eq]
  · let h : A → ℂ := fun x => θ x * f (E.symm x)
    change (∫ x, h x ∂μ.measure) = _
    rw [← hE.integral_comp E.toMeasurableEquiv.measurableEmbedding h]
    apply integral_congr_ae
    filter_upwards [] with x
    change θ (E x) * f (E.symm (E x)) = θ (E x) * f x
    rw [E.symm_apply_apply]

theorem weightedBoundedOnCompacts_conjugation
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
    [IsTopologicalRing A] (g : Aˣ) {θ : A → ℂ}
    (hθ : WeightedBoundedOnCompacts (adjointEtaWeight F) θ) :
    WeightedBoundedOnCompacts (adjointEtaWeight F) (θ ∘ conjugationHomeomorph g) := by
  intro S hS
  obtain ⟨C,hC⟩ := hθ _ (hS.image (conjugationHomeomorph g).continuous)
  refine ⟨C, fun y hy => ?_⟩
  have h := hC _ (mem_image_of_mem (conjugationHomeomorph g) hy)
  simpa only [Function.comp_apply, adjointEtaWeight, conjugationHomeomorph_apply,
    adjointEta_conj] using h

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The weighted bound for a regular nonelliptic orbit follows from the regular
orbital bounds in smaller semisimple algebras. -/
def SubgroupNonellipticFourierBound
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A] [MeasurableSpace A]
    [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A) (x : A) : Prop :=
  SubgroupOrbitalBoundsBelow.{u,v} F (finrank F A) →
  ∀ Γ : Subgroup Aˣ, IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
  x ∈ regularSet F A → ¬ IsEllipticElement x →
  ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure (conjugationCentralizer x)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer x))),
    IsCompatible (conjugationCentralizer x) μG μH ν →
    ∀ hconv : OrbitalIntegralConverges x ν,
      HasWeightedDensity μ.measure (adjointEtaWeight F) (distributionFourier ψ hB.isSymm
        hB.nondegenerate μ (subgroupOrbitalDistribution x Γ ν hconv))

set_option maxHeartbeats 2500000 in
theorem subgroupNonellipticFourierBound
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) (x : A) : SubgroupNonellipticFourierBound F ψ B hB μ x := by
  intro ih Γ hΓ hfin hcomm hx hxEll _ _ μG _ μH _ _ νG hG hconv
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
  have hconvM := orbitalIntegralConverges_levi_of_map_parabolicOrbitalPoint F X K hK
    νG νM ν μK c hcTop hOrbital hconv
  have hΩ := isClosedEmbedding_orbitalPoint_of_regular (X : A) hX
  obtain ⟨ι, I, k, m, hTerm⟩ := subgroupParabolicOrbitalIntegral F he X K Γ hΓ hX hK
    hcomm hfin νG νM hM.right_invariant ν μG c hcTop hΩ hOrbital hconv hconvM
  let : Fintype ι := I
  let K₀ := parabolicCompactOpenSubgroup (X : A) K Γ hΓ
  let hK₀ := isCompact_parabolicCompactOpenSubgroup (X : A) K Γ hΓ hK
  let μ₀ := μG.comap (K₀.toSubgroup.subtype : K₀ →* Aˣ)
  have : μ₀.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) (f := K₀.toSubgroup.subtype) μG
      K₀.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨μM, hFourier⟩ := idempotentParabolicAveragedFourier e he ψ hB μ
    (K₀ : Set Aˣ) hK₀ μ₀ ν
  let L := parabolicLeviSubgroup F X Γ
  have : Γ.FiniteIndex := hfin
  have hOrbM : subgroupOrbitalDistribution X L νM hconvM ∈ regularSubgroupOrbitals F L univ :=
    ⟨X, hXM, mem_univ _, inferInstance, inferInstance, μMG, inferInstance,
      μJ, inferInstance, inferInstance, νM, hM, hconvM, rfl⟩
  obtain ⟨θ, hθ, hLeviDensity, hθw⟩ := ih M hDim L (isOpen_parabolicLeviSubgroup F X Γ hΓ)
    (finiteIndex_parabolicLeviSubgroup F X Γ) (commutator_le_parabolicLeviSubgroup F X Γ hcomm)
    ψ _ hBM μM univ _ hOrbM
  let θi (i : ι) := θ ∘ conjugationHomeomorph (m i)
  have hθi (i : ι) := conjugation_density hBM μM (m i) θ hθ
  choose r hr hrTest hrw using fun i : ι =>
    subgroupParabolicWeightedDensity F he K₀ hK₀ μG μMG μ μM ν (θi i) K inf_le_left hK hfac
      ⟨X,hX⟩ (hθi i).1 (weightedBoundedOnCompacts_conjugation F (m i) hθw)
  let R (i : ι) := r i ∘ conjugationHomeomorph (k i).val
  have hR (i : ι) := conjugation_density hB μ (k i).val (r i) (hr i)
  have hSummand (i : ι) (f : SchwartzBruhat A) :
      subgroupOrbitalDistribution X L νM hconvM (subgroupParabolicTest F he K₀ hK₀ μ₀ ν
        (m i) (k i).val (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f)) =
      ∫ x, R i x * f x ∂μ.measure := by
    let g := Hecke.TestFunction.pullback (conjugationHomeomorph (k i).val).symm f
    let p := parabolicConstantTerm F he ν (compactConjugationAverage (K₀ : Set Aˣ) hK₀ μ₀ g)
    rw [subgroupParabolicTest, ← pairingFourierSB_pullback_conjugation ψ hB μ, hFourier,
      ← pairingFourierSB_pullback_conjugation ψ hBM μM]
    change distributionFourier ψ hBM.isSymm hBM.nondegenerate μM
      (subgroupOrbitalDistribution X L νM hconvM)
      (Hecke.TestFunction.pullback (conjugationHomeomorph (m i)).symm p) = _
    calc
      _ = ∫ y, θ y * Hecke.TestFunction.pullback (conjugationHomeomorph (m i)).symm p y
          ∂μM.measure := hLeviDensity _
      _ = ∫ y, θi i y * p y ∂μM.measure := (hθi i).2 p
      _ = ∫ x, r i x * g x ∂μ.measure := (hrTest i g).symm
      _ = _ := (hR i).2 f
  let rSum (x : A) := ∑ i, R i x
  have hrSum : LocallyIntegrable rSum μ.measure :=
    locallyIntegrable_finsetSum Finset.univ fun i _ => (hR i).1
  have hc : c.toReal ≠ 0 := (ENNReal.toReal_pos hc₀ hcTop).ne'
  refine ⟨c.toReal⁻¹ • rSum, hrSum.smul _, ?_, ?_⟩
  · intro f
    have hScaled :
        c.toReal • distributionFourier ψ hB.isSymm hB.nondegenerate μ
          (subgroupOrbitalDistribution (X : A) Γ νG hconv) f = ∫ x, rSum x * f x ∂μ.measure := by
      rw [distributionFourier_apply, hTerm]
      calc
        _ = ∑ i, ∫ x, R i x * f x ∂μ.measure :=
          Finset.sum_congr rfl fun i _ => hSummand i f
        _ = _ := by
          simp only [rSum, Finset.sum_mul]
          symm
          exact integral_finsetSum Finset.univ fun i _ =>
            (hR i).1.integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport
    calc
      _ = c.toReal⁻¹ • (c.toReal • distributionFourier ψ hB.isSymm hB.nondegenerate μ
          (subgroupOrbitalDistribution (X : A) Γ νG hconv) f) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c.toReal⁻¹ • ∫ x, rSum x * f x ∂μ.measure := congrArg (c.toReal⁻¹ • ·) hScaled
      _ = _ := by
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [] with x
        exact (smul_mul_assoc c.toReal⁻¹ (rSum x) (f x)).symm
  · intro S hS
    choose C hC using fun i => weightedBoundedOnCompacts_conjugation F (k i).val
      (θ := r i) (hrw i) S hS
    refine ⟨|c.toReal⁻¹| * ∑ i, C i, fun y hy => ?_⟩
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (adjointEtaWeight_nonneg F y)) ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hC i y hy

end Langlands.HarmonicAnalysis.UnitConjugation
