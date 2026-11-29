import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Langlands.HarmonicAnalysis.UnitConjugation.CartanCompactParameters
import Langlands.HarmonicAnalysis.UnitConjugation.CartanDiscriminantNegativePower
import Langlands.HarmonicAnalysis.UnitConjugation.CartanLogMajorant
import Langlands.HarmonicAnalysis.UnitConjugation.FiniteRegularCartanClasses
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedCartanOrbitalBoundStatement
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanWeylFormula
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalConvergence
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSetConull
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # The logarithmic discriminant majorant for regular Cartans -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Measure QuotientIntegration Set _root_.Topology
open LinearHaarScaling.Internal (absE absE_ne_top)
open scoped ENNReal

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]

section OneCartan

variable {x : A}

local notation "C" => Subalgebra.centralizer F (Set.singleton x)
local notation "H" => conjugationCentralizer x
local notation "Q" => LeftQuotient H

omit [IsTopologicalRing A] in
private theorem isClosedEmbedding_cartanOrbitalPoint
    (hx : x ∈ regularSet F A) (hC : ∀ y z : C, y * z = z * y)
    (y : C) (hy : (y : A) ∈ regularSet F A) :
    IsClosedEmbedding (fun q : Q => cartanOrbitalPoint F x hC (q, y)) := by
  have hStab := (regularCartanNeighborhood F A x hx).2 y hy |>.2.1
  have h (J : Subgroup Aˣ) (hJ : J = conjugationCentralizer (y : A))
      (p : LeftQuotient J → A)
      (hp : ∀ g : Aˣ, p (leftQuotientMap J g) =
        ((g⁻¹ : Aˣ) : A) * (y : A) * (g : A)) : IsClosedEmbedding p := by
    subst J
    have heq : p = orbitalPoint (y : A) := by
      funext q
      induction q using Quotient.inductionOn with
      | h g => exact hp g
    rw [heq]
    exact isClosedEmbedding_orbitalPoint_of_regular (F := F) (y : A) hy
  exact h H hStab.symm _ (fun g => cartanOrbitalPoint_mk F x hC g y)

set_option maxHeartbeats 600000 in
/-- On each regular Cartan saturation the logarithmic discriminant majorant
is integrable on the intersection with any compact set. -/
theorem integrableOn_cartanLogMajorant_of_normalizedBound
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (hNorm : NormalizedCartanOrbitalBoundStatement.{u, v})
    (hx : x ∈ regularSet F A) (hC : ∀ y z : C, y * z = z * y)
    [MeasurableSpace Q] [BorelSpace Q] (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure Q) (hν : IsCompatible H μG μH ν)
    (μC : Measure C) [μC.IsAddHaarMeasure] (μA : Measure A) [μA.IsAddHaarMeasure]
    (S : Set A) (hS : IsCompact S) (m : ℕ) :
    IntegrableOn (fun Y =>
      (1 + |Real.log (absE (adjointEta F Y)).toReal|) ^ m /
        Real.sqrt (absE (adjointEta F Y)).toReal)
      (S ∩ (cartanOrbitalPoint F x hC '' {z | (z.2 : A) ∈ regularSet F A})) μA := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : NormedRing A := Langlands.BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := Langlands.BaseChange.finiteAlgebraNormedAlgebra F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : IsModuleTopology F C := isModuleTopology_submodule (C).toSubmodule
  have : LocallyCompactSpace C := locallyCompactSpace_of_finiteDimensional F C
  have : SecondCountableTopology F := GeneralLocalField.secondCountableTopology F
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have : SecondCountableTopology C := inferInstance
  have : SecondCountableTopology Aᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology Q := (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  have : LocallyCompactSpace Aˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)).locallyCompactSpace
  have : LocallyCompactSpace Q := leftQuotient_locallyCompactSpace H
  have : ν.Regular := hν.regular
  have : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  have : IsReduced C := (regularCentralizerStructure F A x hx).2.2.2
  let p := cartanOrbitalPoint F x hC
  let Δ (Y : A) := (absE (adjointEta F Y)).toReal
  let δ (y : C) := Δ (y : A)
  obtain ⟨_, r, hr, hpow⟩ := haarAbsoluteValueComparison F
  have hΔ : Continuous Δ := by
    have hEq : Δ = fun Y => ‖adjointEta F Y‖ ^ r := funext fun Y => hpow _
    rw [hEq]
    exact (Real.continuous_rpow_const hr.le).comp (continuous_adjointEta F A).norm
  have hδ : Continuous δ := hΔ.comp continuous_subtype_val
  have hδ0 (y : C) : 0 ≤ δ y := ENNReal.toReal_nonneg
  have hinv (q : Q) (y : C) : Δ (p (q, y)) = δ y := by
    induction q using Quotient.inductionOn with
    | h g =>
      change (absE (adjointEta F (((g⁻¹ : Aˣ) : A) * (y : A) * (g : A)))).toReal = _
      rw [show (g : A) = (((g⁻¹ : Aˣ)⁻¹ : Aˣ) : A) by simp, adjointEta_conj]
  obtain ⟨K, hK, hparams⟩ := exists_compact_cartanParameters F C hC S hS
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hδ.continuousOn
  have hB' (y : C) (hy : y ∈ K) : δ y ∈ Icc 0 B :=
    ⟨hδ0 y, by simpa only [Real.norm_eq_abs, abs_of_nonneg (hδ0 y)] using hB y hy⟩
  let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
  obtain ⟨ε, hε, hneg⟩ := cartanDiscriminantNegativePower F A (C).toSubmodule xC hx
  have hneg' : IntegrableOn (fun y : C => δ y ^ (-(ε / r))) K μC := by
    have hE : (fun y : C => δ y ^ (-(ε / r))) =
        fun y : C => ‖adjointEta F (y : A)‖ ^ (-ε) := by
      funext y
      change (absE (adjointEta F (y : A))).toReal ^ (-(ε / r)) = _
      rw [hpow, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      field_simp [hr.ne']
    rw [hE]
    exact (hneg μC).integrableOn_isCompact hK
  obtain ⟨L, hLc, hLo, hSL⟩ := CompactOpenExhaustion.exists_superset S hS
  let f : SchwartzBruhat A := Hecke.TestFunction.characteristic ⟨hLc.isClosed, hLo⟩ hLc
  obtain ⟨b, _, hab⟩ := hNorm F A x hx hC μG μH ν hν f
  have hbound (y : C) : ENNReal.ofReal (Real.sqrt (δ y)) *
      (∫⁻ q, S.indicator 1 (p (q, y)) ∂ν) ≤ ENNReal.ofReal b := by
    by_cases hy : (y : A) ∈ regularSet F A
    · let E := (fun q : Q => p (q, y)) ⁻¹' L
      have hEmbed := isClosedEmbedding_cartanOrbitalPoint F hx hC y hy
      have hEc : IsCompact E := hEmbed.isCompact_preimage hLc
      have hEm : MeasurableSet E := hEmbed.continuous.measurable hLo.measurableSet
      have hEf : ν E ≠ ∞ := hEc.measure_lt_top.ne
      have hf : (fun q : Q => f (p (q, y))) = E.indicator (fun _ => (1 : ℂ)) := by
        funext q
        change (L : Set A).indicator (fun _ => (1 : ℂ)) (p (q, y)) = _
        exact (indicator_comp_right (fun q : Q => p (q, y))).symm
      have hReal : Real.sqrt (δ y) * (ν E).toReal ≤ b := by
        have h := hab y hy
        rw [hf, integral_indicator_const _ hEm, norm_smul, norm_one, mul_one,
          Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at h
        exact h
      have hL : (∫⁻ q, (L : Set A).indicator 1 (p (q, y)) ∂ν) = ν E := by
        simp_rw [Pi.one_def, ← indicator_comp_right (fun q : Q => p (q, y))]
        exact lintegral_indicator_one hEm
      calc
        _ ≤ ENNReal.ofReal (Real.sqrt (δ y)) * (∫⁻ q, (L : Set A).indicator 1 (p (q, y)) ∂ν) := by
          gcongr
        _ = ENNReal.ofReal (Real.sqrt (δ y) * (ν E).toReal) := by
          rw [hL, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_toReal hEf]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hReal
    · have hzero : adjointEta F (y : A) = 0 := by
        simpa only [regularSet, mem_ofPred_eq, not_ne_iff] using hy
      have hz : δ y = 0 := by
        change (absE (adjointEta F (y : A))).toReal = 0
        rw [hpow, hzero, norm_zero, Real.zero_rpow hr.ne']
      simp [hz]
  obtain ⟨c, hc, _, hWeyl⟩ := lintegral_cartanOrbitalPoint F A hx hC μG μH ν hν μC μA
  apply integrableOn_logPower_div_sqrt_of_cartanWeyl ν μC μA
    (continuous_cartanOrbitalPoint F x hC).measurable hΔ.measurable hδ.measurable
    hδ0 hinv hS.measurableSet hK.measurableSet hK.measure_lt_top.ne hB' (div_pos hε hr)
    hneg' hc _ _ ENNReal.ofReal_ne_top hbound m
  · intro f hf
    simpa only [δ, Δ, ENNReal.ofReal_toReal (absE_ne_top _)] using hWeyl f hf
  · intro q y _ hy
    induction q using Quotient.inductionOn with
    | h g =>
      apply hparams y g⁻¹
      change cartanOrbitalPoint F x hC (leftQuotientMap H g, y) ∈ S at hy
      simpa only [conjugationHomeomorph_apply, inv_inv, cartanOrbitalPoint_mk] using hy

end OneCartan

set_option maxHeartbeats 600000 in
/-- Finitely many regular Cartan saturations give a locally integrable
logarithmic discriminant majorant on the algebra. -/
theorem locallyIntegrable_cartanLogMajorant_of_normalizedBound
    [MeasurableSpace A] [BorelSpace A]
    (hNorm : NormalizedCartanOrbitalBoundStatement.{u, v})
    (μA : Measure A) [μA.IsAddHaarMeasure] (m : ℕ) :
    LocallyIntegrable (fun Y =>
      (1 + |Real.log (absE (adjointEta F Y)).toReal|) ^ m /
        Real.sqrt (absE (adjointEta F Y)).toReal) μA := by
  classical
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology F := GeneralLocalField.secondCountableTopology F
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : LocallyCompactSpace Aˣ := hval.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  let : MeasurableSpace Aˣ := borel Aˣ
  have : BorelSpace Aˣ := ⟨rfl⟩
  let μG : Measure Aˣ := Measure.haar
  have : μG.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure Aˣ).IsHaarMeasure
  have : μG.IsMulRightInvariant :=
    pairingUnitHaarUnimodularity F A (traceFormPairing F A) μG
      isInvariantPairing_traceFormPairing
  obtain ⟨I, hI, hcover⟩ := finiteRegularCartanClasses F A
  let C (i : A) := Subalgebra.centralizer F ({i} : Set A)
  have hC (i : {x // x ∈ I}) : ∀ y z : C i.val, y * z = z * y :=
    (regularCentralizerStructure F A i.val (hI i.val i.property)).2.2.1
  let U (i : {x // x ∈ I}) :=
    cartanOrbitalPoint F i.val (hC i) '' {z | (z.2 : A) ∈ regularSet F A}
  apply locallyIntegrable_iff.mpr
  intro S hS
  apply integrableOn_of_ae_finite_saturations μA hS.measurableSet I.attach U
  · filter_upwards [ae_restrict_of_ae (regularSetConull F A μA)] with Y hY
    obtain ⟨x, ⟨hx, g, hcomm⟩, _⟩ := hcover Y hY
    let i : {x // x ∈ I} := ⟨x, hx⟩
    let y : C x := ⟨(g : A) * Y * ((g⁻¹ : Aˣ) : A),
      (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 hcomm.eq⟩
    refine ⟨i, Finset.mem_attach I i, ?_⟩
    refine ⟨(leftQuotientMap (conjugationCentralizer x) g, y),
      (conj_mem_regularSet_iff F g Y).2 hY, ?_⟩
    rw [cartanOrbitalPoint_mk]
    change ((g⁻¹ : Aˣ) : A) * ((g : A) * Y * ((g⁻¹ : Aˣ) : A)) * (g : A) = Y
    simp [mul_assoc]
  · intro i _
    let x := i.val
    let H := conjugationCentralizer x
    have hH : IsClosed (H : Set Aˣ) := by
      have hEq : (H : Set Aˣ) = {g : Aˣ | (g : A) * x = x * (g : A)} :=
        Set.ext (mem_conjugationCentralizer_iff x)
      rw [hEq]
      exact isClosed_eq (Units.continuous_val.mul_const x) (continuous_const.mul Units.continuous_val)
    have : LocallyCompactSpace H := hH.locallyCompactSpace
    have : SecondCountableTopology H :=
      (IsEmbedding.subtypeVal (p := fun g : Aˣ => g ∈ H)).secondCountableTopology
    let : MeasurableSpace (LeftQuotient H) := borel _
    have : BorelSpace (LeftQuotient H) := ⟨rfl⟩
    let μH : Measure H := Measure.haar
    have : μH.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure H).IsHaarMeasure
    have : μH.IsMulRightInvariant := ⟨fun t => by
      have hc (s : H) : (s : Aˣ).val ∈ C x :=
        (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
          ((mem_conjugationCentralizer_iff x s.val).1 s.property).symm
      have heq : (· * t) = (t * ·) := funext fun s => by
        apply Subtype.ext
        apply Units.ext
        exact congrArg Subtype.val (hC i ⟨_, hc s⟩ ⟨_, hc t⟩)
      rw [heq, map_mul_left_eq_self]⟩
    obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH μG μH
    have : IsModuleTopology F (C x) := isModuleTopology_submodule (C x).toSubmodule
    have : LocallyCompactSpace (C x) := locallyCompactSpace_of_finiteDimensional F (C x)
    have : IsTopologicalAddGroup (C x) := IsModuleTopology.isTopologicalAddGroup F (C x)
    exact integrableOn_cartanLogMajorant_of_normalizedBound F hNorm (hI x i.property)
      (hC i) μG μH ν hν Measure.addHaar μA S hS m

end Langlands.HarmonicAnalysis.UnitConjugation
