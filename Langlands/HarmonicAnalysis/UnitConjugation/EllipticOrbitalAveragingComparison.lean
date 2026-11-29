import Langlands.Analysis.Local.CentralQuotientFiniteFiber
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.HarmonicAnalysis.UnitConjugation.CartanOrbitalFourierConstancy
import Langlands.HarmonicAnalysis.UnitConjugation.CentralQuotientFourierPairing
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationSliceMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticCentralizerCompact
import Langlands.HarmonicAnalysis.UnitConjugation.PairingUnitHaar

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

set_option maxHeartbeats 1000000 in
theorem ellipticOrbitalAveragingComparison : EllipticOrbitalAveragingComparisonStatement.{u, v} := by
  classical
  intro hHowe F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro ψ B hB μ x hx hEll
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
  refine ⟨ρ, hρ, fun K hK => ?_⟩
  obtain ⟨hTrans, _, hComm, _⟩ := regularCentralizerStructure F A x hx
  obtain ⟨U, hU, hReg, hMaj, hEq⟩ := cartanOrbitalFourierConstancy hHowe F A ψ B
    hB.isSymm hB.nondegenerate μ x hx hComm ν hν.right_invariant hconv K hK
  obtain ⟨r, hr, hRunits, hSU, V, c, hVc, hVo, _, hVimg, hMap⟩ :=
    conjugationSliceMeasure F A C.toSubmodule xC U hU hTrans.sup_eq_top μ.measure μC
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
    let z (a : A) : QZ := QuotientGroup.mk (u a)
    have hz : Continuous z := QuotientGroup.continuous_mk.comp huC
    let P (t : (A × C) × QZ) : (A × C) × QZ := (t.1, (z t.1.1)⁻¹ * t.2)
    have hP : MeasurePreserving P (σ.prod ρ) (σ.prod ρ) :=
      (MeasurePreserving.id σ).skew_product
        (((hz.comp (continuous_fst.comp continuous_fst)).inv.mul continuous_snd).measurable)
        (ae_of_all _ fun b => (measurePreserving_mul_left ρ (z b.1)⁻¹).map_eq)
    have hiJP : Integrable (J ∘ P) (σ.prod ρ) := hP.integrable_comp_of_integrable hiJ
    have hAct (q : QZ) (b : A × C) : fHat (γ q⁻¹ (Φ b)) = (J ∘ P) (b, q) := by
      induction q using QuotientGroup.induction_on with
      | H w =>
        change fHat (conj w⁻¹ (conj (u b.1) b.2)) =
          fHat (cartanOrbitalPoint F x hComm (leftQuotientMap H ((u b.1)⁻¹ * w), b.2))
        rw [cartanOrbitalPoint_mk]
        simp only [conj, conjugationHomeomorph_apply, inv_inv, mul_inv_rev, Units.val_mul, mul_assoc]
    have hKernel (q : QZ) :
        (∫ Y, f Y * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g (γ q Y) ∂μ.measure) =
          ∫ b, (J ∘ P) (b, q) ∂σ := by
      rw [centralQuotientFourierPairing F A ψ B hB μ q f g]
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
      change (∫ W, g W * k W ∂μ.measure) = _
      rw [hDiff, integral_const_mul, integral_indicator hVo.measurableSet]
      rw [hΦmap, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at hIntegralMap
      rw [hIntegralMap]
      exact integral_congr_ae (ae_of_all _ fun b => hAct q b)
    have hInner (b : A × C) (hb : b.2 ∈ S) :
        (∫ q, J (b, q) ∂ρ) = distributionFourier ψ hB.isSymm hB.nondegenerate μ
          (orbitalDistribution x ν hconv) f := by
      let j (q : Q) := fHat (cartanOrbitalPoint F x hComm (q, b.2))
      have hj : Continuous j := fHat.continuous.comp
        ((continuous_cartanOrbitalPoint F x hComm).comp (continuous_id.prodMk continuous_const))
      calc
        _ = ∫ q : Q, j q ∂ν := by
          have hi := integral_map hp.measurable.aemeasurable
            (hj.measurable.aestronglyMeasurable (μ := ρ.map p))
          rw [hp.map_eq] at hi
          exact hi.symm
        _ = _ := hEq b.2 (hSU hb) f hf
    change (∫ q : QZ, ∫ Y, f Y * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
      (γ q Y) ∂μ.measure ∂ρ) = _
    simp_rw [hKernel]
    calc
      _ = ∫ t, (J ∘ P) t ∂σ.prod ρ := (integral_prod_symm _ hiJP).symm
      _ = ∫ t, J t ∂σ.prod ρ := by
        have hi := integral_map hP.measurable.aemeasurable
          (hJm.aestronglyMeasurable (μ := (σ.prod ρ).map P))
        rw [hP.map_eq] at hi
        exact hi.symm
      _ = ∫ b, ∫ q, J (b, q) ∂ρ ∂σ := integral_prod J hiJ
      _ = _ := by
        have heq := integral_congr_ae (hSae.mono hInner)
        rw [heq, integral_const, Complex.real_smul]

end Langlands.HarmonicAnalysis.UnitConjugation
