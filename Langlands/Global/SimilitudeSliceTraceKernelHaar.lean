import Langlands.Global.SimilitudeFiniteTwistKernelProduct
import Langlands.Global.SimilitudeSliceTraceWeilScaling

/-! # Common Weil normalization of the two trace kernel measures -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Metric Module NumberField Set
  Langlands.Algebra Langlands.Global Langlands.QuotientIntegration Langlands.Shimura
  Langlands.HarmonicAnalysis.UnitConjugation
open scoped ENNReal NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace finiteAdelicBorel

private theorem exists_pos_map_eq_smul
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (E : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μ.map E = c • ν := by
  let : LocallyCompactSpace H := E.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology H :=
    E.symm.toHomeomorph.isEmbedding.secondCountableTopology
  let : (μ.map E).IsHaarMeasure := E.isHaarMeasure_map _
  exact ⟨haarScalarFactor (μ.map E) ν, haarScalarFactor_pos_of_isHaarMeasure _ _,
    isMulLeftInvariant_eq_smul _ _⟩

private theorem eq_smul_map_symm_of_map_eq_smul
    {G H : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (E : G ≃ₜ H) {μ : Measure G} {ν : Measure H} {c : ℝ≥0} (h : μ.map E = c • ν) :
    μ = c • ν.map E.symm := by
  have hm := E.toMeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq.mp h
  change μ = (c • ν).map E.symm at hm
  rwa [Measure.map_smul c E.symm.continuous.measurable.aemeasurable] at hm

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]

local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "Bv" v:max => (K v ⊗[ℚ] B)
local notation "L" ρ:max v:max => AlgebraInvolution.similitudeLieAlgebra
  (AlgebraInvolution.baseChange ρ (K v))
local notation "Af" => FiniteAdeles ℚ
local notation "BR" => ℝ ⊗[ℚ] B

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
private local instance (v : V) : TopologicalSpace (Bv v) := moduleTopology (K v) _
private local instance (v : V) : NontriviallyNormedField (K v) := completionNormedField v
private local instance (v : V) : NormedRing (Bv v) :=
  leftRegularNormedRing (finBasis (K v) (Bv v))
private local instance (v : V) : NormedAlgebra (K v) (Bv v) :=
  leftRegularNormedAlgebra (finBasis (K v) (Bv v))
private local instance (v : V) : IsUltrametricDist (Bv v) :=
  leftRegularNormedRing_ultrametric (finBasis (K v) (Bv v))

attribute [local instance 2000] LieRing.ofAssociativeRing

private local instance : TopologicalSpace BR := moduleTopology ℝ BR
private local instance : IsModuleTopology ℝ BR := ⟨rfl⟩
private local instance : NormedRing BR := BaseChange.finiteAlgebraNormedRing ℝ BR
private local instance : NormedAlgebra ℝ BR := BaseChange.finiteAlgebraNormedAlgebra ℝ BR
private local instance : CompleteSpace BR := FiniteDimensional.complete ℝ BR

private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance (ρ : AlgebraInvolution ℚ B) : T2Space ρ.SlicePoints :=
  ρ.slicePoints_t2Space
private local instance (ρ : AlgebraInvolution ℚ B) : LocallyCompactSpace ρ.SlicePoints :=
  ρ.slicePoints_locallyCompactSpace
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.realSlice := by
  let : SecondCountableTopology (ρ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology ρ ℝ
  exact TopologicalSpace.Subtype.secondCountableTopology _
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.FiniteAdelicPoints :=
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  KottwitzLocal.points_secondCountableTopology ρ Af
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.SlicePoints :=
  inferInstanceAs (SecondCountableTopology (ρ.realSlice × ρ.FiniteAdelicPoints))
private local instance (ρ : AlgebraInvolution ℚ B) : BorelSpace ρ.FiniteAdelicPoints := ⟨rfl⟩
private local instance (σ ρ : AlgebraInvolution ℚ B) :
    MeasurableSpace (σ.realSpecialUnitaryUnits ρ) := borel _
private local instance (σ ρ : AlgebraInvolution ℚ B) :
    BorelSpace (σ.realSpecialUnitaryUnits ρ) := ⟨rfl⟩

omit [IsSimpleRing B] in
private theorem one_mem_localSplitTraceChartImage
    (ρ : AlgebraInvolution ℚ B) (v : V) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (e : closedBall (0 : L ρ v) r ≃ₜ (ρ.baseChange (K v)).normSimilitudeCongruence hr.le hr₁)
    (he : ∀ x, ((ρ.baseChange (K v)).underlyingUnit (e x).val : Bv v) =
      NormedSpace.exp ((x.val : L ρ v) : Bv v)) :
    1 ∈ ρ.localSplitTraceChartImage v hr hr₁ e := by
  let x : closedBall (0 : L ρ v) r := ⟨0, mem_closedBall_self hr.le⟩
  unfold localSplitTraceChartImage similitudeLieChartImage
  refine ⟨e x, ⟨x, ?_, rfl⟩, ?_⟩
  · exact Set.mem_add.mpr ⟨0, AddSubgroup.zero_mem _, 0, AddSubgroup.zero_mem _, zero_add _⟩
  · apply (ρ.baseChange (K v)).underlyingUnit_injective (algebraMap (K v) (Bv v)).injective
    apply Units.ext
    rw [he x]
    exact NormedSpace.exp_zero

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind} {a : Bˣ} {ha : σ (a : B) = a}
  {Λ : Subring B} (C : σ.FiniteTwistTraceCylinders hσ a ha Λ)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "T" => AlgebraInvolution.rationalNormMultiplierNormOne σ hσ
local notation "p" => AlgebraInvolution.rationalNormMultiplierSliceMap b σ hσ
local notation "q" => AlgebraInvolution.rationalTwistNormMultiplierSliceMap b σ hσ a ha
local notation "E" => σ.rationalNormMultiplierSliceKernelProductEquiv b hσ
local notation "E'" => σ.rationalTwistNormMultiplierSliceKernelProductEquiv b hσ a ha
local notation "eI" => σ.rationalNormMultiplierRealKernelEquiv hσ
local notation "eI'" => σ.rationalTwistNormMultiplierRealKernelEquiv hσ a ha
local notation "pI" => MonoidHom.comp (rationalNormMultiplierMap σ hσ ℝ)
  (Subgroup.subtype (realSlice σ))
local notation "qI" => MonoidHom.comp (rationalTwistNormMultiplierMap σ hσ ℝ a ha)
  (Subgroup.subtype (realSlice (τ)))
local notation "pF" => rationalFiniteNormMultiplierMap σ hσ
local notation "qF" => rationalTwistFiniteNormMultiplierMap σ hσ a ha
local notation "D" => σ.finiteLocalCylinder C.levels
local notation "D'" => AlgebraInvolution.finiteLocalCylinder (τ) C.twistLevels

private local instance : MeasurableSpace (pI).ker := borel _
private local instance : BorelSpace (pI).ker := ⟨rfl⟩
private local instance : MeasurableSpace (qI).ker := borel _
private local instance : BorelSpace (qI).ker := ⟨rfl⟩
private local instance : MeasurableSpace (pF).ker := borel _
private local instance : BorelSpace (pF).ker := ⟨rfl⟩
private local instance : MeasurableSpace (qF).ker := borel _
private local instance : BorelSpace (qF).ker := ⟨rfl⟩

private theorem one_mem_finiteTwistTraceCylinder : (1 : σ.FiniteAdelicPoints) ∈ D := by
  intro v
  rw [_root_.map_one]
  by_cases hv : v ∈ C.exceptional
  · rw [C.levels_eq_of_mem hv]
    exact one_mem_localSplitTraceChartImage σ v _ _ _ (C.charts v).box.haar.1
  · rw [C.levels_eq_of_notMem hv]
    exact Subgroup.one_mem _

private theorem one_mem_twistFiniteTwistTraceCylinder : (1 : (τ).FiniteAdelicPoints) ∈ D' := by
  intro v
  rw [_root_.map_one]
  by_cases hv : v ∈ C.exceptional
  · rw [C.twistLevels_eq_of_mem hv]
    exact one_mem_localSplitTraceChartImage (τ) v _ _ _ (C.charts v).twistBox.haar.1
  · rw [C.twistLevels_eq_of_notMem hv]
    exact Subgroup.one_mem _

variable (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)

/-- The product of real trace Haar and normalized finite kernel Haar on the slice kernel. -/
def FiniteTwistTraceCylinders.sliceKernelTraceHaar :
    Measure (p).toMonoidHom.rangeRestrict.ker :=
  (σ.rationalNormMultiplierSliceKernelTraceProduct hσ (C.kernelHaar hfg hspan)).map (E).symm

/-- The corresponding reference measure for the twisted slice kernel. -/
def FiniteTwistTraceCylinders.twistSliceKernelTraceHaar :
    Measure (q).toMonoidHom.rangeRestrict.ker :=
  (σ.rationalTwistNormMultiplierSliceKernelTraceProduct hσ a ha
    (C.twistKernelHaar hfg hspan)).map (E').symm

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The Weil kernel Haar measures for matched finite cylinders and normalized real
trace densities are scaled from the two reference measures by a common positive scalar. -/
theorem FiniteTwistTraceCylinders.exists_common_smul_sliceKernelTraceHaar
    {m : Measure σ.SlicePoints} {m' : Measure (τ).SlicePoints} {μD : Measure T}
    (w : OpenImageKernelWeilData (p).toMonoidHom σ.rationalSliceSubgroup m μD)
    (w' : OpenImageKernelWeilData (q).toMonoidHom (τ).rationalSliceSubgroup m' μD)
    (hp : IsOpenMap p) (hq : IsOpenMap q)
    {μI : Measure σ.realSlice} {μI' : Measure (τ).realSlice}
    {μF : Measure σ.FiniteAdelicPoints} {μF' : Measure (τ).FiniteAdelicPoints}
    (hm : σ.IsSliceProductHaar μI μF m) (hm' : (τ).IsSliceProductHaar μI' μF' m')
    (hI : σ.HasSliceTraceDensity μI 1) (hI' : (τ).HasSliceTraceDensity μI' 1)
    {factor : V → ℝ≥0}
    (hμ : σ.IsCongruenceTamagawaFiniteProduct Λ σ.localSimilitudeTraceHaar factor 1 μF)
    (hμ' : (τ).IsCongruenceTamagawaFiniteProduct Λ (τ).localSimilitudeTraceHaar factor 1 μF')
    (hfactor : ∀ v ∈ C.exceptional, factor v ≠ 0)
    (hbase : ∀ v ∉ C.exceptional, factor v * σ.localSimilitudeTraceBaseMass Λ v = 1) :
    ∃ c : ℝ≥0, 0 < c ∧
      w.kernelMeasure = c • C.sliceKernelTraceHaar b hfg hspan ∧
      w'.kernelMeasure = c • C.twistSliceKernelTraceHaar b hfg hspan := by
  let ν := C.kernelHaar hfg hspan
  let ν' := C.twistKernelHaar hfg hspan
  let H := σ.rationalNormMultiplierSliceKernelTraceProduct hσ ν
  let H' := σ.rationalTwistNormMultiplierSliceKernelTraceProduct hσ a ha ν'
  obtain ⟨hν, hν', hf, hf'⟩ := C.measure_eq_centralMassFactor_mul_kernelHaar hfg hspan hμ hμ' hbase
  obtain ⟨hK, hKt⟩ := C.centralMassFactor_ne_zero_ne_top hfactor
  obtain ⟨he, het, hF⟩ := hf 1 (one_mem_finiteTwistTraceCylinder C)
  obtain ⟨he', he't, hF'⟩ := hf' 1 (one_mem_twistFiniteTwistTraceCylinder C)
  have hmass (g : σ.FiniteAdelicPoints) (hg : g ∈ D) :
      ν (rightCosetFiber (pF).ker D g) = ν (rightCosetFiber (pF).ker D 1) :=
    (ENNReal.mul_right_inj hK hKt).mp ((hf g hg).2.2.symm.trans hF)
  have hmass' (g : (τ).FiniteAdelicPoints) (hg : g ∈ D') :
      ν' (rightCosetFiber (qF).ker D' g) = ν' (rightCosetFiber (qF).ker D' 1) :=
    (ENNReal.mul_right_inj hK hKt).mp ((hf' g hg).2.2.symm.trans hF')
  let : LocallyCompactSpace (pF).ker :=
    (σ.isClosed_rationalNormMultiplierMap_ker hσ b Af).locallyCompactSpace
  let : LocallyCompactSpace (qF).ker :=
    (σ.isClosed_rationalTwistNormMultiplierMap_ker hσ b Af a ha).locallyCompactSpace
  let : SecondCountableTopology (pF).ker := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (qF).ker := TopologicalSpace.Subtype.secondCountableTopology _
  let : ν.IsHaarMeasure := hν
  let : ν'.IsHaarMeasure := hν'
  let : SigmaFinite ν := SigmaFinite.of_isFiniteMeasureOnCompacts ν
  let : SigmaFinite ν' := SigmaFinite.of_isFiniteMeasureOnCompacts ν'
  let : (σ.realSpecialUnitaryTraceHaar σ).IsHaarMeasure :=
    (σ.realSpecialUnitaryTraceHaar_spec σ).1
  let : (σ.realSpecialUnitaryTraceHaar (τ)).IsHaarMeasure :=
    (σ.realSpecialUnitaryTraceHaar_spec (τ)).1
  let : H.IsHaarMeasure :=
    prod.instIsHaarMeasure ((σ.realSpecialUnitaryTraceHaar σ).map (eI).symm) ν
  let : H'.IsHaarMeasure :=
    prod.instIsHaarMeasure ((σ.realSpecialUnitaryTraceHaar (τ)).map (eI').symm) ν'
  let : LocallyCompactSpace (p).toMonoidHom.rangeRestrict.ker :=
    (isClosed_singleton.preimage ((p).continuous.subtype_mk _)).locallyCompactSpace
  let : LocallyCompactSpace (q).toMonoidHom.rangeRestrict.ker :=
    (isClosed_singleton.preimage ((q).continuous.subtype_mk _)).locallyCompactSpace
  let : SecondCountableTopology (p).toMonoidHom.rangeRestrict.ker :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (q).toMonoidHom.rangeRestrict.ker :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let := w.kernelHaar
  let := w'.kernelHaar
  obtain ⟨c, hcpos, hc⟩ := exists_pos_map_eq_smul (E) w.kernelMeasure H
  obtain ⟨c', _, hc'⟩ := exists_pos_map_eq_smul (E') w'.kernelMeasure H'
  have hcc := σ.eq_weilKernelTraceScalars_of_finiteFiberMass b hσ a ha w w' hp hq hm hm' hI hI'
    hc hc' (C.isCompact_isOpen hfg hspan).2 (C.isCompact_isOpen_twist hfg hspan).2
    (C.image_eq hfg hspan) hK hKt he het he' he't hF hF' hmass hmass'
    (finBasis ℝ σ.realCentralSkew) (finBasis ℝ (σ.rationalSpecialUnitaryLie.baseChange ℝ))
    (finBasis ℝ ((τ).rationalSpecialUnitaryLie.baseChange ℝ))
  subst c'
  exact ⟨c, hcpos, eq_smul_map_symm_of_map_eq_smul (E).toHomeomorph hc,
    eq_smul_map_symm_of_map_eq_smul (E').toHomeomorph hc'⟩

end Langlands.Shimura.AlgebraInvolution
