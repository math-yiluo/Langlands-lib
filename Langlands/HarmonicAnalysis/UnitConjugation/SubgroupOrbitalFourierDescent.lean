import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupParabolicOrbitalIntegral
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierDescentProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalConvergence

/-! # Parabolic descent of local integrability for subgroup orbital Fourier transforms -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open Function MeasureTheory Set UnitConjugation UnitConjugation.IdempotentCentralizer
  QuotientIntegration _root_.Topology
open scoped BigOperators

/-- Local integrability of the orbital Fourier transform at `X` for every open
finite-index subgroup of units containing the commutators. -/
def SubgroupOrbitalFourierRegularityAt.{u, v} (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] (X : A) : Prop :=
  ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
      ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
        (μ : AdditiveHaarMeasure A),
        ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
          [BorelSpace (LeftQuotient (conjugationCentralizer X))]
          (μG : Measure Aˣ) [μG.IsHaarMeasure]
          (μH : Measure (conjugationCentralizer X)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
          (ν : Measure (LeftQuotient (conjugationCentralizer X))),
          IsCompatible (conjugationCentralizer X) μG μH ν →
          ∀ hconv : OrbitalIntegralConverges X ν,
            ∃ Θ : A → ℂ, LocallyIntegrable Θ μ.measure ∧
              ∀ f : SchwartzBruhat A,
                distributionFourier ψ hB.isSymm hB.nondegenerate μ
                  (subgroupOrbitalDistribution X Γ ν hconv) f = ∫ Y, Θ Y * f Y ∂μ.measure

/-- Local integrability at a Levi point for the large subgroups of its unit group
implies local integrability for the large subgroups of the ambient unit group. -/
def SubgroupOrbitalFourierDescentStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    (e : A), IsIdempotentElem e →
    ∀ X : Subalgebra.centralizer F ({e} : Set A), (X : A) ∈ regularSet F A →
      SubgroupOrbitalFourierRegularityAt F (Subalgebra.centralizer F ({e} : Set A)) X →
      SubgroupOrbitalFourierRegularityAt F A (X : A)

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

theorem subgroupOrbitalFourierDescent : SubgroupOrbitalFourierDescentStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ e he X hX hLevi
    _ _ _ _ _ _ Γ hΓ hfin hcomm ψ B hB μ _ _ μG _ μH _ _ νG hG hconv
  let M : Subalgebra F A := Subalgebra.centralizer F ({e} : Set A)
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
  obtain ⟨θ, hθ, hLeviDensity⟩ := hLevi L (isOpen_parabolicLeviSubgroup F X Γ hΓ)
    (finiteIndex_parabolicLeviSubgroup F X Γ) (commutator_le_parabolicLeviSubgroup F X Γ hcomm)
    ψ _ hBM μM μMG μJ νM hM hconvM
  let θi (i : ι) := θ ∘ conjugationHomeomorph (m i)
  have hθi (i : ι) := conjugation_density hBM μM (m i) θ hθ
  choose r hr hrTest using fun i : ι =>
    idempotentParabolicAveragedDensity F he K₀ hK₀ hvalA μG μ μM ν (θi i) (hθi i).1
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
  refine ⟨c.toReal⁻¹ • rSum, hrSum.smul _, fun f => ?_⟩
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

end Langlands.HarmonicAnalysis
