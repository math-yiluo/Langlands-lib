import Langlands.Analysis.Local.CentralQuotientFiniteFiber
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.HarmonicAnalysis.UnitConjugation.CartanOrbitalFourierConstancy
import Langlands.HarmonicAnalysis.UnitConjugation.CentralQuotientFourierPairing
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationSliceMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticCentralizerCompact
import Langlands.HarmonicAnalysis.UnitConjugation.PairingUnitHaar
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalDistribution

/-! # Comparison of an elliptic Fourier orbital distribution with a smooth average -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory Metric QuotientIntegration Set _root_.Topology
open scoped ENNReal

universe u v

/-- A regular elliptic Fourier orbital distribution agrees on each compact
test support, up to a positive scalar, with the conjugation average of a
Fourier-transformed test supported on its regular elliptic Cartan saturation. -/
def EllipticOrbitalAveragingComparisonStatement : Prop :=
  LieAlgebraHoweFinitenessStatement.{u, v} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (x : A), x ∈ regularSet F A → IsEllipticElement x →
      let H := conjugationCentralizer x
      let Q := LeftQuotient H
      let QZ := Aˣ ⧸ Subgroup.center Aˣ
      ∀ [MeasurableSpace Q] [BorelSpace Q] (μG : Measure Aˣ) [μG.IsHaarMeasure]
        (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        (ν : Measure Q), IsCompatible H μG μH ν →
        ∀ (hconv : OrbitalIntegralConverges x ν) [MeasurableSpace QZ] [BorelSpace QZ],
          ∃ ρ : Measure QZ, ρ.IsHaarMeasure ∧
            ∀ K : Set A, IsCompact K → ∃ (g : SchwartzBruhat A) (m : ℝ), 0 < m ∧
              support (g : A → ℂ) ⊆ conjugationSaturation
                {y | y ∈ regularSet F A ∧ y * x = x * y ∧ IsEllipticElement y} ∧
              ∀ f : SchwartzBruhat A, support (f : A → ℂ) ⊆ K →
                (∫ q, ∫ Y, f Y * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
                  (centralQuotientConjugation F q Y) ∂μ.measure ∂ρ) =
                (m : ℂ) * distributionFourier ψ hB.isSymm hB.nondegenerate μ
                  (orbitalDistribution x ν hconv) f

/-- A regular elliptic subgroup orbital distribution gives the weighted
elliptic average with the indicator of its orbital cell. -/
def SubgroupEllipticOrbitalAveragingComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (Γ : Subgroup Aˣ) [Γ.Normal], IsOpen (Γ : Set Aˣ) →
    (∀ (ω : Set A), IsCompact ω → ∀ (L : AddSubgroup A), IsOpen (L : Set A) →
      FiniteDimensional ℂ ((subgroupInvariantSupportedIn Γ ω).map (restrictToLatticeTests L))) →
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (x : A), x ∈ regularSet F A → IsEllipticElement x →
      let H := conjugationCentralizer x
      let Q := LeftQuotient H
      let QZ := Aˣ ⧸ Subgroup.center Aˣ
      ∀ [MeasurableSpace Q] [BorelSpace Q] (μG : Measure Aˣ) [μG.IsHaarMeasure]
        (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        (ν : Measure Q), IsCompatible H μG μH ν →
        ∀ (hconv : OrbitalIntegralConverges x ν) [MeasurableSpace QZ] [BorelSpace QZ],
          ∃ (ρ : Measure QZ) (W : QZ → ℂ), ρ.IsHaarMeasure ∧
            (∀ a : Aˣ, W (a : QZ) =
              (subgroupOrbitCell H Γ).indicator (fun _ => 1) (leftQuotientMap H a)) ∧
            Continuous W ∧ (∀ q, ‖W q‖ ≤ 1) ∧
            (∀ (q : QZ) (t : Aˣ), t ∈ Γ → W (q * (t : QZ)) = W q) ∧
            ∀ K : Set A, IsCompact K → ∃ (g : SchwartzBruhat A) (m : ℝ), 0 < m ∧
              support (g : A → ℂ) ⊆ conjugationSaturation
                {y | y ∈ regularSet F A ∧ y * x = x * y ∧ IsEllipticElement y} ∧
              ∀ f : SchwartzBruhat A, support (f : A → ℂ) ⊆ K →
                (∫ q, ∫ Y, f Y * (W q * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
                  (centralQuotientConjugation F q Y)) ∂μ.measure ∂ρ) =
                (m : ℂ) * distributionFourier ψ hB.isSymm hB.nondegenerate μ
                  (subgroupOrbitalDistribution x Γ ν hconv) f

set_option maxHeartbeats 1000000 in
theorem subgroupEllipticOrbitalAveragingComparison :
    SubgroupEllipticOrbitalAveragingComparisonStatement.{u, v} := by
  classical
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro Γ _ hΓ hHowe ψ B hB μ x hx hEll
  dsimp only
  intro _ _ μG _ μH _ _ ν hν hconv _ _
  let H := conjugationCentralizer x
  let Q := LeftQuotient H
  let Z := Subgroup.center Aˣ
  let QZ := Aˣ ⧸ Z
  let C := Subalgebra.centralizer F ({x} : Set A)
  let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  have : IsUltrametricDist A := BaseChange.finiteAlgebraNormedRing_ultrametric F A
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace C := FiniteDimensional.proper F C
  have : IsModuleTopology F C := isModuleTopology_submodule C.toSubmodule
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have : SecondCountableTopology C := secondCountableTopology_of_finiteDimensional F C
  let μC : Measure C := Measure.addHaar
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : T2Space Aˣ := hval.isEmbedding.t2Space
  have : LocallyCompactSpace Aˣ := hval.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Q := (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  have : SecondCountableTopology QZ :=
    (QuotientGroup.isOpenQuotientMap_mk (N := Z)).secondCountableTopology
  have hH : IsClosed (H : Set Aˣ) := by
    have h : (H : Set Aˣ) = {u : Aˣ | (u : A) * x = x * u} :=
      Set.ext (mem_conjugationCentralizer_iff x)
    rw [h]
    exact isClosed_eq (Units.continuous_val.mul_const x) (continuous_const.mul Units.continuous_val)
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set Aˣ)
  have : μG.IsMulRightInvariant := pairingUnitHaarUnimodularity F A B μG hB
  have hZH : Z ≤ H := fun u hu => (mem_conjugationCentralizer_iff x u).2
    (commute_of_mem_center_units F u hu x)
  have hCompact := ellipticCentralizerCompact F A x hx hEll
  obtain ⟨ρ, hρ, hp⟩ := centralQuotientFiniteFiber H hH hZH hCompact μG μH ν hν
  let : ρ.IsHaarMeasure := hρ
  let p := centralQuotientProjection hZH
  let γ := centralQuotientConjugation F (A := A)
  let conj (u : Aˣ) (y : A) := conjugationHomeomorph u y
  let cell := subgroupOrbitCell H Γ
  have hCell : IsClopen cell := isClopen_subgroupOrbitCell H Γ hΓ
  have hpC : Continuous p := (continuous_leftQuotientProjection hZH).comp
    (normalLeftQuotientHomeomorph Z).symm.continuous
  let W (q : QZ) := cell.indicator (fun _ => (1 : ℂ)) (p q)
  have hW : Continuous W := (hCell.continuous_indicator continuous_const).comp hpC
  have hWNorm (q : QZ) : ‖W q‖ ≤ 1 := by
    by_cases h : p q ∈ cell <;> simp [W, h]
  have hCellMem (a : Aˣ) : p (a : QZ) ∈ cell ↔ a ∈ H ⊔ Γ := by
    change leftQuotientMap H a ∈ cell ↔ a ∈ H ⊔ Γ
    exact Set.ext_iff.mp (preimage_subgroupOrbitCell H Γ) a
  have hRight (q : QZ) (t : Aˣ) (ht : t ∈ Γ) : W (q * (t : QZ)) = W q := by
    induction q using QuotientGroup.induction_on with
    | H a =>
      change W (↑(a * t) : QZ) = W (a : QZ)
      have h := (H ⊔ Γ).mul_mem_cancel_right (y := a) ((show Γ ≤ H ⊔ Γ from le_sup_right) ht)
      simp only [W, indicator, hCellMem, h]
  have hLeft (q : QZ) (t : Aˣ) (ht : t ∈ Γ) : W ((t : QZ) * q) = W q := by
    induction q using QuotientGroup.induction_on with
    | H a =>
      change W (↑(t * a) : QZ) = W (a : QZ)
      have h := (H ⊔ Γ).mul_mem_cancel_left (y := a) ((show Γ ≤ H ⊔ Γ from le_sup_right) ht)
      simp only [W, indicator, hCellMem, h]
  refine ⟨ρ, W, hρ, fun _ => rfl, hW, hWNorm, hRight, fun K hK => ?_⟩
  obtain ⟨hTrans, _, hComm, _⟩ := regularCentralizerStructure F A x hx
  have hInv (t : Aˣ) (ht : t ∈ Γ) :
      MeasurePreserving (rightTranslate H t) (ν.restrict cell) (ν.restrict cell) :=
    measurePreserving_rightTranslate_restrict_subgroupOrbitCell H Γ hΓ ν ht (hν.right_invariant t)
  obtain ⟨U, hU, hReg, hMaj, hEq⟩ := subgroupCartanOrbitalFourierConstancy F A Γ hHowe ψ B
    hB.isSymm hB.nondegenerate μ x hx hComm (ν.restrict cell) hInv (fun f => (hconv f).restrict) K hK
  let N := Units.val '' (Γ : Set Aˣ)
  have hN : N ∈ 𝓝 (1 : A) :=
    (hval.isOpenMap _ hΓ).mem_nhds ⟨1, Γ.one_mem, Units.val_one⟩
  obtain ⟨r, hr, hRunits, hRN, hSU, V, c, hVc, hVo, _, hVimg, hMap⟩ :=
    conjugationSliceMeasureWithin F A C.toSubmodule xC U hU N hN hTrans.sup_eq_top μ.measure μC
  let R := closedBall (1 : A) r
  let S := closedBall xC r
  let σ := (μ.measure.restrict R).prod (μC.restrict S)
  let d := σ.real univ
  have hRc : IsCompact R := isCompact_closedBall _ _
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hRo : IsClopen R := IsUltrametricDist.isClopen_closedBall _ hr.ne'
  have hSo : IsOpen S := IsUltrametricDist.isOpen_closedBall _ hr.ne'
  have : IsFiniteMeasure (μ.measure.restrict R) := ⟨by simpa using hRc.measure_lt_top (μ := μ.measure)⟩
  have : IsFiniteMeasure (μC.restrict S) := ⟨by simpa using hSc.measure_lt_top (μ := μC)⟩
  have hd : 0 < d := by
    have ha : 0 < μ.measure R := hRo.isOpen.measure_pos μ.measure ⟨1, mem_closedBall_self hr.le⟩
    have hb : 0 < μC S := hSo.measure_pos μC ⟨xC, mem_closedBall_self hr.le⟩
    apply ENNReal.toReal_pos _ (measure_lt_top σ univ).ne
    rw [show σ univ = μ.measure R * μC S from by
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ]]
    exact mul_ne_zero ha.ne' hb.ne'
  let u (a : A) : Aˣ := if ha : a ∈ R then (hRunits ha).unit else 1
  have hu (a : A) (ha : a ∈ R) : (u a : A) = a := by
    simp only [u, dite_eq_left ha, IsUnit.unit_spec]
  have huΓ (a : A) : u a ∈ Γ := by
    by_cases ha : a ∈ R
    · obtain ⟨t, ht, htval⟩ := hRN ha
      have he : u a = t := Units.val_injective ((hu a ha).trans htval.symm)
      exact he ▸ ht
    · simp [u, ha]
  have huC : Continuous u := by
    apply hval.isInducing.continuous_iff.2
    have h : (fun a => (u a : A)) = R.piecewise id (fun _ => 1) := by
      funext a
      by_cases ha : a ∈ R
      · simp only [piecewise_eq_of_mem R _ _ ha, id_eq, hu a ha]
      · simp only [piecewise_eq_of_notMem R _ _ ha, u, dite_eq_right ha, Units.val_one]
    change Continuous (fun a => (u a : A))
    rw [h]
    exact continuous_id.piecewise (by simp [hRo.frontier_eq]) continuous_const
  let Φ (b : A × C) := conj (u b.1) (b.2 : A)
  have hΦ : Continuous Φ :=
    (((Units.continuous_val.comp huC).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul
      ((Units.continuous_coe_inv.comp huC).comp continuous_fst)
  have hΦeq (b : A × C) (hb : b.1 ∈ R) :
      Φ b = sliceConjugation F A C.toSubmodule b := by
    change (u b.1 : A) * (b.2 : A) * ((u b.1)⁻¹ : Aˣ).val =
      b.1 * (b.2 : A) * Ring.inverse b.1
    have hInv : Ring.inverse b.1 = ((u b.1)⁻¹ : Aˣ).val :=
      (congrArg Ring.inverse (hu b.1 hb)).symm.trans (Ring.inverse_unit (u b.1))
    rw [hInv, hu b.1 hb]
  have hRae : ∀ᵐ b : A × C ∂σ, b.1 ∈ R :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hRo.isClosed.measurableSet)
  have hSae : ∀ᵐ b : A × C ∂σ, b.2 ∈ S :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hSo.measurableSet)
  have hΦmap : σ.map Φ = c • μ.measure.restrict V :=
    (Measure.map_congr (hRae.mono fun b hb => hΦeq b hb)).trans hMap
  let g₀ : SchwartzBruhat A := Hecke.TestFunction.characteristic ⟨hVc.isClosed, hVo⟩ hVc
  let g : SchwartzBruhat A := ((c : ℝ) : ℂ) • g₀
  refine ⟨g, d, hd, ?_, fun f hf => ?_⟩
  · intro W hW
    have hWV : W ∈ V := by
      by_contra h
      apply hW
      change ((c : ℝ) : ℂ) * V.indicator (fun _ => (1 : ℂ)) W = 0
      rw [indicator_of_notMem h, mul_zero]
    obtain ⟨⟨a, y⟩, ⟨ha, hy⟩, he⟩ := hVimg hWV
    have hyr := hReg y (hSU hy)
    have hye := ((regularCartanNeighborhood F A x hx).2 y hyr).2.2.mpr hEll
    exact mem_conjugationSaturation_iff.mpr ⟨u a, y, ⟨hyr,
      ((IdempotentCentralizer.mem_centralizer_singleton_iff F).1 y.property).symm, hye⟩,
      (hΦeq (a, y) ha).trans he⟩
  · let fHat := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f
    let J (t : (A × C) × QZ) := fHat (cartanOrbitalPoint F x hComm (p t.2, t.1.2))
    have hJm : Measurable J :=
      fHat.continuous.measurable.comp ((continuous_cartanOrbitalPoint F x hComm).measurable.comp
        ((hp.measurable.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
    obtain ⟨M, hM⟩ := hMaj fHat
    have hiM := hp.integrable_comp_of_integrable (hconv M)
    have hiJ : Integrable J (σ.prod ρ) := (hiM.comp_snd σ).mono hJm.aestronglyMeasurable (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hSae] with t ht
      exact hM t.1.2 (hSU ht) (p t.2))
    let JW (t : (A × C) × QZ) := W t.2 * J t
    have hJWm : Measurable JW := (hW.measurable.comp measurable_snd).mul hJm
    have hiJW : Integrable JW (σ.prod ρ) :=
      hiJ.mono hJWm.aestronglyMeasurable (ae_of_all _ fun t => by
        rw [show ‖JW t‖ = ‖W t.2‖ * ‖J t‖ from norm_mul _ _]
        exact mul_le_of_le_one_left (norm_nonneg _) (hWNorm _))
    let z (a : A) : QZ := QuotientGroup.mk (u a)
    have hz : Continuous z := QuotientGroup.continuous_mk.comp huC
    let P (t : (A × C) × QZ) : (A × C) × QZ := (t.1, (z t.1.1)⁻¹ * t.2)
    have hP : MeasurePreserving P (σ.prod ρ) (σ.prod ρ) :=
      (MeasurePreserving.id σ).skew_product
        (((hz.comp (continuous_fst.comp continuous_fst)).inv.mul continuous_snd).measurable)
        (ae_of_all _ fun b => (measurePreserving_mul_left ρ (z b.1)⁻¹).map_eq)
    have hiJP : Integrable (JW ∘ P) (σ.prod ρ) := hP.integrable_comp_of_integrable hiJW
    have hAct (q : QZ) (b : A × C) : fHat (γ q⁻¹ (Φ b)) = (J ∘ P) (b, q) := by
      induction q using QuotientGroup.induction_on with
      | H w =>
        change fHat (conj w⁻¹ (conj (u b.1) b.2)) =
          fHat (cartanOrbitalPoint F x hComm (leftQuotientMap H ((u b.1)⁻¹ * w), b.2))
        rw [cartanOrbitalPoint_mk]
        simp only [conj, conjugationHomeomorph_apply, inv_inv, mul_inv_rev, Units.val_mul, mul_assoc]
    have hKernel (q : QZ) :
        (∫ Y, f Y * (W q * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g (γ q Y)) ∂μ.measure) =
          ∫ b, (JW ∘ P) (b, q) ∂σ := by
      have hWeight : (∫ Y, f Y * (W q * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
          (γ q Y)) ∂μ.measure) =
          W q * ∫ Y, f Y * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g (γ q Y) ∂μ.measure := by
        rw [← integral_const_mul]
        congr 1
        funext Y
        ring
      rw [hWeight, centralQuotientFourierPairing F A ψ B hB μ q f g]
      let k (W : A) := fHat (γ q⁻¹ W)
      have hk : Continuous k := fHat.continuous.comp
        ((continuous_centralQuotientConjugation F).comp (continuous_const.prodMk continuous_id))
      have hIntegralMap := integral_map hΦ.measurable.aemeasurable
        (hk.measurable.aestronglyMeasurable (μ := σ.map Φ))
      have hDiff : (fun W => g W * k W) =
          fun W => ((c : ℝ) : ℂ) * V.indicator k W := by
        funext W
        change (((c : ℝ) : ℂ) * V.indicator (fun _ => (1 : ℂ)) W) * k W = _
        by_cases hW : W ∈ V <;> simp [hW]
      change W q * (∫ Y, g Y * k Y ∂μ.measure) = _
      rw [hDiff, integral_const_mul, integral_indicator hVo.measurableSet]
      rw [hΦmap, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at hIntegralMap
      rw [hIntegralMap, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with b
      change W q * fHat (γ q⁻¹ (Φ b)) = W ((z b.1)⁻¹ * q) * (J ∘ P) (b, q)
      rw [hAct q b]
      have hShift : W ((z b.1)⁻¹ * q) = W q := hLeft q (u b.1)⁻¹ (Γ.inv_mem (huΓ _))
      rw [hShift]
    have hInner (b : A × C) (hb : b.2 ∈ S) :
        (∫ q, JW (b, q) ∂ρ) = distributionFourier ψ hB.isSymm hB.nondegenerate μ
          (subgroupOrbitalDistribution x Γ ν hconv) f := by
      let j (q : Q) := fHat (cartanOrbitalPoint F x hComm (q, b.2))
      have hj : Continuous j := fHat.continuous.comp
        ((continuous_cartanOrbitalPoint F x hComm).comp (continuous_id.prodMk continuous_const))
      calc
        _ = ∫ q : QZ, cell.indicator j (p q) ∂ρ := by
          apply integral_congr_ae
          filter_upwards [] with q
          by_cases h : p q ∈ cell <;> simp [JW, J, W, j, h]
        _ = ∫ q : Q, cell.indicator j q ∂ν := by
          have hi := integral_map hp.measurable.aemeasurable
            ((hj.measurable.indicator hCell.isOpen.measurableSet).aestronglyMeasurable (μ := ρ.map p))
          rw [hp.map_eq] at hi
          exact hi.symm
        _ = ∫ q : Q in cell, j q ∂ν := integral_indicator hCell.isOpen.measurableSet
        _ = _ := hEq b.2 (hSU hb) f hf
    change (∫ q : QZ, ∫ Y, f Y * (W q * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
      (γ q Y)) ∂μ.measure ∂ρ) = _
    simp_rw [hKernel]
    calc
      _ = ∫ t, (JW ∘ P) t ∂σ.prod ρ := (integral_prod_symm _ hiJP).symm
      _ = ∫ t, JW t ∂σ.prod ρ := by
        have hi := integral_map hP.measurable.aemeasurable
          (hJWm.aestronglyMeasurable (μ := (σ.prod ρ).map P))
        rw [hP.map_eq] at hi
        exact hi.symm
      _ = ∫ b, ∫ q, JW (b, q) ∂ρ ∂σ := integral_prod JW hiJW
      _ = _ := by
        have heq := integral_congr_ae (hSae.mono hInner)
        rw [heq, integral_const, Complex.real_smul]

theorem ellipticOrbitalAveragingComparison : EllipticOrbitalAveragingComparisonStatement.{u, v} := by
  intro hHowe F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro ψ B hB μ x hx hEll
  dsimp only
  intro _ _ μG _ μH _ _ ν hν hconv _ _
  have hOpen : IsOpen ((⊤ : Subgroup Aˣ) : Set Aˣ) := by
    rw [Subgroup.coe_top]
    exact isOpen_univ
  have hFinite (ω : Set A) (hω : IsCompact ω) (L : AddSubgroup A) (hL : IsOpen (L : Set A)) :
      FiniteDimensional ℂ ((subgroupInvariantSupportedIn ⊤ ω).map (restrictToLatticeTests L)) := by
    rw [subgroupInvariantSupportedIn_top]
    exact hHowe F A ω hω L hL
  obtain ⟨ρ, W, hρ, hW, _, _, _, hEq⟩ :=
    subgroupEllipticOrbitalAveragingComparison F A ⊤ hOpen hFinite ψ B hB μ x hx hEll
      μG μH ν hν hconv
  have hCell : subgroupOrbitCell (conjugationCentralizer x) ⊤ = univ :=
    subgroupOrbitCell_eq_univ _ _ (sup_top_eq _)
  have hOne (q : Aˣ ⧸ Subgroup.center Aˣ) : W q = 1 := by
    induction q using QuotientGroup.induction_on with
    | H a => simpa [hCell] using hW a
  refine ⟨ρ, hρ, fun K hK => ?_⟩
  obtain ⟨g, m, hm, hg, hEqK⟩ := hEq K hK
  refine ⟨g, m, hm, hg, fun f hf => ?_⟩
  simpa only [hOne, one_mul,
    subgroupOrbitalDistribution_eq_orbitalDistribution x ⊤ (sup_top_eq _)] using hEqK f hf

end Langlands.HarmonicAnalysis.UnitConjugation
