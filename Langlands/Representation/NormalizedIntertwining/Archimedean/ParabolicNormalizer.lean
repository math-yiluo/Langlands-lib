import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviNormalizer
import Langlands.Representation.NormalizedIntertwining.Archimedean.SourceRadicalStandard

/-! # A normalizing function for a block parabolic subgroup -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean
open scoped ENNReal NNReal

variable {F : Type} [RCLike F]

local instance glBorelPN {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpacePN {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance unitsBorelPN : MeasurableSpace (Fˣ) := borel _
local instance unitsBorelSpacePN : BorelSpace (Fˣ) := ⟨rfl⟩
local instance unitsSecondCountablePN : SecondCountableTopology (Fˣ) :=
  (show Topology.IsEmbedding (Units.val : Fˣ → F) from
    Units.isEmbedding_val₀).isInducing.secondCountableTopology
local instance matrixSecondCountablePN {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance matrixLocallyCompactPN {n : ℕ} :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
local instance glSecondCountablePN {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance glLocallyCompactPN {n : ℕ} : LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace
local instance subgroupBorelPN {n : ℕ} (H : Subgroup (Langlands.GeneralLinear n F)) :
    MeasurableSpace H := borel _
local instance subgroupBorelSpacePN {n : ℕ} (H : Subgroup (Langlands.GeneralLinear n F)) :
    BorelSpace H := ⟨rfl⟩
local instance radicalBorelPN {n : ℕ} (A : BlockShape n) : MeasurableSpace (A.unipotentRadical F) :=
  borel _
local instance radicalBorelSpacePN {n : ℕ} (A : BlockShape n) :
    BorelSpace (A.unipotentRadical F) := ⟨rfl⟩

variable [MeasurableSpace F] [BorelSpace F] {N : ℕ}

omit [MeasurableSpace F] [BorelSpace F] in
theorem isClosed_unipotentRadical (A : BlockShape N) :
    IsClosed (A.unipotentRadical F : Set (A.parabolic F)) := by
  have h : (A.unipotentRadical F : Set (A.parabolic F)) = (A.leviProjection F) ⁻¹' {1} := rfl
  rw [h]
  exact isClosed_singleton.preimage (A.leviProjectionContinuous F).continuous

instance parabolic_locallyCompact (A : BlockShape N) : LocallyCompactSpace (A.parabolic F) :=
  (A.isClosed_parabolic F).isClosedEmbedding_subtypeVal.locallyCompactSpace

instance unipotentRadical_locallyCompact (A : BlockShape N) :
    LocallyCompactSpace (A.unipotentRadical F) :=
  (isClosed_unipotentRadical A).isClosedEmbedding_subtypeVal.locallyCompactSpace

omit [MeasurableSpace F] [BorelSpace F] in
theorem decompositionHomeomorph_symm_val (A : BlockShape N) (u : A.unipotentRadical F)
    (m : A.Levi F) :
    (((A.decompositionHomeomorph F).symm (u, m) : A.parabolic F) : Langlands.GeneralLinear N F) =
      u.val.val * A.leviEmbedding F m := rfl

/-- **A normalizing function for the block parabolic.** In the coordinates `p = u m` of the
parabolic `P_A = U_A M_A`, the product of the radical entry measure and of the measures
`borelHaar` of the blocks is right invariant, and there is a continuous `ζ ≥ 0` on `GL_N(F)`
with `∫_M ∫_U ζ(u m g) du dm = 1` for every `g`. -/
theorem exists_parabolic_normalizer (A : BlockShape N) (μT : Measure Fˣ) [μT.IsHaarMeasure]
    [SigmaFinite μT] (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ ζ : Langlands.GeneralLinear N F → ℝ≥0, Continuous ζ ∧
      ∀ g, ∫⁻ m, ∫⁻ u, (ζ (scalarRadicalPattern A (fun _ => True) u * A.leviEmbedding F m * g) :
          ℝ≥0∞) ∂(Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)
        ∂(Measure.pi fun i => borelHaar μT μ (A.size i)) = 1 := by
  let e := A.decompositionHomeomorph F
  let ν := A.radicalBlockEntryMeasure F μ
  have : ∀ ij, SigmaFinite (ν ij) := fun ij =>
    inferInstanceAs (SigmaFinite (A.radicalBlockEntryMeasure F μ ij))
  have : ∀ ij, (ν ij).IsAddHaarMeasure := fun ij =>
    inferInstanceAs ((A.radicalBlockEntryMeasure F μ ij).IsAddHaarMeasure)
  have hUH : (A.radicalEntryMeasure F μ).IsHaarMeasure := A.radicalCoordinateMeasure_isHaar F ν
  have hUR : (A.radicalEntryMeasure F μ).IsMulRightInvariant :=
    A.radicalCoordinateMeasure_isMulRightInvariant F ν
  have hMH : (Measure.pi fun i => borelHaar μT μ (A.size i)).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  have hMR : (Measure.pi fun i => borelHaar μT μ (A.size i)).IsMulRightInvariant :=
    Measure.pi.isMulRightInvariant _
  have : SecondCountableTopology (A.parabolic F) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (A.unipotentRadical F) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace (A.unipotentRadical F) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite (A.radicalEntryMeasure F μ) := IsHaarMeasure.sigmaFinite _
  have : (A.radicalEntryMeasure F μ).IsOpenPosMeasure := inferInstance
  have hMpos : (Measure.pi fun i => borelHaar μT μ (A.size i)).IsOpenPosMeasure := inferInstance
  have hMsf : SFinite (Measure.pi fun i => borelHaar μT μ (A.size i)) := inferInstance
  have hUpos : (A.radicalEntryMeasure F μ).IsOpenPosMeasure := inferInstance
  have hPpos : ((A.radicalEntryMeasure F μ).prod
      (Measure.pi fun i => borelHaar μT μ (A.size i))).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure
  have hPfin : IsFiniteMeasureOnCompacts ((A.radicalEntryMeasure F μ).prod
      (Measure.pi fun i => borelHaar μT μ (A.size i))) := inferInstance
  let μP := (A.radicalEntryMeasure F μ).prod (Measure.pi fun i => borelHaar μT μ (A.size i))
  let μH : Measure (A.parabolic F) := μP.map e.symm
  have he : Measurable e.symm := e.symm.continuous.measurable
  have : IsFiniteMeasureOnCompacts μH := IsFiniteMeasureOnCompacts.map μP e.symm
  have : μH.IsOpenPosMeasure := e.symm.continuous.isOpenPosMeasure_map e.symm.surjective
  have hRight : μH.IsMulRightInvariant := by
    constructor
    intro p0
    obtain ⟨⟨u0, m0⟩, rfl⟩ : ∃ q, e.symm q = p0 := e.symm.surjective p0
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hf' : Measurable fun p : A.parabolic F => f (p * e.symm (u0, m0)) :=
      hf.comp (measurable_mul_const _)
    rw [lintegral_map hf (measurable_mul_const _), lintegral_map hf' he, lintegral_map hf he]
    let v : A.Levi F → A.unipotentRadical F := fun m =>
      ⟨A.leviInParabolic F m * u0.val * (A.leviInParabolic F m)⁻¹,
        (A.unipotentRadicalNormal F).conj_mem _ u0.property _⟩
    have hpt : ∀ (u : A.unipotentRadical F) (m : A.Levi F),
        e.symm (u, m) * e.symm (u0, m0) = e.symm (u * v m, m * m0) := by
      intro u m
      apply Subtype.ext
      rw [Subgroup.coe_mul, decompositionHomeomorph_symm_val, decompositionHomeomorph_symm_val,
        decompositionHomeomorph_symm_val, map_mul]
      simp only [v, Subgroup.coe_mul, leviInParabolic_val, Subgroup.coe_inv]
      group
    have h1 : Measurable fun q : A.unipotentRadical F × A.Levi F => f (e.symm q * e.symm (u0, m0)) :=
      hf'.comp he
    have h2 : Measurable fun q : A.unipotentRadical F × A.Levi F => f (e.symm q) := hf.comp he
    rw [lintegral_prod_symm' _ h1, lintegral_prod_symm' _ h2]
    simp only [hpt]
    have hin : ∀ m : A.Levi F, ∫⁻ u, f (e.symm (u * v m, m * m0)) ∂(A.radicalEntryMeasure F μ) =
        ∫⁻ u, f (e.symm (u, m * m0)) ∂(A.radicalEntryMeasure F μ) := fun m =>
      lintegral_mul_right_eq_self (fun u => f (e.symm (u, m * m0))) (v m)
    simp only [hin]
    exact lintegral_mul_right_eq_self
      (fun m => ∫⁻ u, f (e.symm (u, m)) ∂(A.radicalEntryMeasure F μ)) m0
  obtain ⟨ρ, hρc, hρ, -⟩ := QuotientIntegration.exists_continuous_isNormalizingFunction
    (A.parabolic F) (A.isClosed_parabolic F) μH
  refine ⟨ρ, hρc, fun g => ?_⟩
  have h := hρ.lintegral_eq_one g
  have hm : Measurable fun p : A.parabolic F => (ρ (p.val * g) : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp (hρc.comp (continuous_subtype_val.mul continuous_const))).measurable
  have hm' : Measurable fun q : A.unipotentRadical F × A.Levi F =>
      (ρ ((e.symm q : A.parabolic F).val * g) : ℝ≥0∞) := hm.comp he
  rw [lintegral_map hm he, lintegral_prod_symm' _ hm'] at h
  have key : ∀ m : A.Levi F,
      ∫⁻ u, (ρ ((e.symm (u, m) : A.parabolic F).val * g) : ℝ≥0∞) ∂(A.radicalEntryMeasure F μ) =
        ∫⁻ x, (ρ (scalarRadicalPattern A (fun _ => True) x * A.leviEmbedding F m * g) : ℝ≥0∞)
          ∂(Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ) := by
    intro m
    have hφ : Measurable fun y : Langlands.GeneralLinear N F =>
        (ρ (y * A.leviEmbedding F m * g) : ℝ≥0∞) :=
      (ENNReal.continuous_coe.comp (hρc.comp
        ((continuous_id.mul continuous_const).mul continuous_const))).measurable
    have hval : Measurable fun u : A.unipotentRadical F => u.val.val :=
      (continuous_subtype_val.comp continuous_subtype_val).measurable
    have hsrp : Measurable (scalarRadicalPattern (F := F) A (fun _ => True)) :=
      (continuous_scalarRadicalPattern _ _).measurable
    calc ∫⁻ u, (ρ ((e.symm (u, m) : A.parabolic F).val * g) : ℝ≥0∞) ∂(A.radicalEntryMeasure F μ)
        = ∫⁻ u, (ρ (u.val.val * A.leviEmbedding F m * g) : ℝ≥0∞) ∂(A.radicalEntryMeasure F μ) := by
          rfl
      _ = ∫⁻ y, (ρ (y * A.leviEmbedding F m * g) : ℝ≥0∞)
            ∂((A.radicalEntryMeasure F μ).map fun u => u.val.val) :=
          (lintegral_map hφ hval).symm
      _ = _ := by
          rw [map_radicalEntryMeasure_val, lintegral_map hφ hsrp]
  simp only [key] at h
  exact h

end Langlands.NormalizedIntertwining.Archimedean
