import Langlands.Representation.NormalizedIntertwining.Archimedean.StageExact
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonRefinement
import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylRadicalMeasures
import Langlands.Representation.Archimedean.TriangularCoordinates
import Langlands.Group.GL.ConjugatedBlockRadicalMeasure
import Langlands.Group.GL.SingletonBlocks
import Langlands.Group.ClosedPolarCompact
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible
import Langlands.Group.GL.UpperTriangularCartan

/-! # Haar measure of `GL_N(F)` in Borel coordinates refined by a block shape -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean Langlands.Archimedean.TriangularCoordinates
open Langlands.GroupScheme.GeneralLinear
open Langlands.Global.RankinSelbergGlobal.GaugeDescent
open scoped ENNReal NNReal

variable {N : ℕ} {F : Type} [RCLike F]

/-- The Borel σ-algebra on `GL_n(F)`, as in `TriangularCoordinates`. -/
local instance glBorelMeasurable {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpace {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance matrixSecondCountable {n : ℕ} : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance matrixLocallyCompact {n : ℕ} : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
local instance glSecondCountable {n : ℕ} : SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance glLocallyCompact {n : ℕ} : LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace
local instance unitsSecondCountable : SecondCountableTopology (Fˣ) :=
  (show Topology.IsEmbedding (Units.val : Fˣ → F) from
    Units.isEmbedding_val₀).isInducing.secondCountableTopology
local instance unitsBorelMeasurable : MeasurableSpace (Fˣ) := borel _
local instance unitsBorelSpace : BorelSpace (Fˣ) := ⟨rfl⟩

theorem singletons_unipotentSubgroup_map_conj_one :
    ((singletons N).unipotentSubgroup F).map (MulAut.conj (1 : Langlands.GeneralLinear N F)).toMonoidHom =
      upperUnipotent N F := by
  have h : (MulAut.conj (1 : Langlands.GeneralLinear N F)).toMonoidHom = MonoidHom.id _ := by
    ext g
    simp
  rw [h, Subgroup.map_id]
  exact singletons_unipotentSubgroup F

variable [MeasurableSpace F] [BorelSpace F]

/-- The singleton coordinate measure on the upper unitriangular group. -/
def upperRadicalMeasure (μ : Measure F) : Measure (upperUnipotent N F) :=
  (singletons N).conjugatedRadicalMeasure F 1 (upperUnipotent N F)
    singletons_unipotentSubgroup_map_conj_one μ 1


theorem upperRadicalMeasure_isHaar (μ : Measure F) [μ.IsAddHaarMeasure] :
    (upperRadicalMeasure (N := N) μ).IsHaarMeasure :=
  (singletons N).conjugatedRadicalMeasure_isHaar F 1 (upperUnipotent N F)
    singletons_unipotentSubgroup_map_conj_one μ 1 one_ne_zero ENNReal.one_ne_top

omit [BorelSpace F] in
theorem map_upperRadicalMeasure_val (μ : Measure F) :
    (upperRadicalMeasure (N := N) μ).map Subtype.val =
      ((singletons N).radicalEntryMeasure F μ).map
        (fun u => (u.val.val : Langlands.GeneralLinear N F)) := by
  rw [upperRadicalMeasure, BlockShape.map_conjugatedRadicalMeasure_val, one_smul]
  congr 1
  funext u
  simp


omit [MeasurableSpace F] [BorelSpace F] in
theorem exists_upperTriangular_mul_unitaryCompact (g : Langlands.GeneralLinear N F) :
    ∃ q ∈ upperTriangularSubgroup N F, ∃ k ∈ unitaryCompact F N, g = q * k := by
  obtain ⟨a, u, k, hk, hg⟩ := PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  have hd : (Iwasawa.diagonalUnits a : Langlands.GeneralLinear N F) = diagonalMatrixUnits F a := by
    apply Units.ext
    simp [Iwasawa.diagonalUnits]
  refine ⟨diagonalMatrixUnits F a * u, ?_, k, hk, by rw [hg, hd]⟩
  exact (upperTriangularSubgroup N F).mul_mem (diagonalMatrixUnits_triangular a) u.property.1

/-- **Haar measure of `GL_N(F)` in Borel coordinates refined by a block shape.** For any Haar
measures, `∫_G f = c ∫ f(diag(d) n_A(z) u_A(x) k)` over the diagonal units `d`, the entries `z`
of the block-diagonal unitriangular part, the entries `x` of the block radical and `k ∈ K`. The
constant `c` does not depend on the shape `A`. -/
theorem exists_lintegral_eq_borel_blocks (μG : Measure (Langlands.GeneralLinear N F))
    [μG.IsHaarMeasure] (μD : Measure (Fin N → Fˣ)) [μD.IsHaarMeasure] [SFinite μD]
    (μ : Measure F) [μ.IsAddHaarMeasure] (μK : Measure (unitaryCompact F N)) [μK.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (A : BlockShape N) (f : Langlands.GeneralLinear N F → ℝ≥0∞), Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ d, ∫⁻ z, ∫⁻ x, ∫⁻ k,
        f (diagonalMatrixUnits F d * A.leviEmbedding F (blockUnipotent A z) *
          scalarRadicalPattern A (fun _ => True) x * k.val)
          ∂μK ∂(Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)
          ∂(Measure.pi fun _ : BlockUnipotentEntries A => μ) ∂μD := by
  have hUclosed : IsClosed (upperUnipotent N F : Set (Langlands.GeneralLinear N F)) := by
    rw [← singletons_unipotentSubgroup F]
    exact (singletons N).isClosed_unipotentSubgroup F
  have : LocallyCompactSpace (upperUnipotent N F) :=
    hUclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace (upperTriangularSubgroup N F) :=
    (isClosed_upperTriangularSubgroup N F).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (upperUnipotent N F) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (upperTriangularSubgroup N F) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (unitaryCompact F N) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : CompactSpace (unitaryCompact F N) :=
    isCompact_iff_compactSpace.mp (Stages.isCompact_unitaryCompact' N)
  let μU := upperRadicalMeasure (N := N) μ
  have : μU.IsHaarMeasure := upperRadicalMeasure_isHaar μ
  let μB := (μD.prod μU).map (triangularCoordinates F N)
  have : μB.IsHaarMeasure := triangularCoordinates_map_isHaar F N μD μU
  obtain ⟨c, hc, he⟩ := CompactFactorization.exists_pos_eq_smul_map_mul_prod μG
    (upperTriangularSubgroup N F) (isClosed_upperTriangularSubgroup N F) (unitaryCompact F N)
    (Stages.isCompact_unitaryCompact' N) exists_upperTriangular_mul_unitaryCompact μB μK
  refine ⟨c, hc, fun A f hf => ?_⟩
  have hmulK : Measurable fun p : upperTriangularSubgroup N F × unitaryCompact F N =>
      (p.1 : Langlands.GeneralLinear N F) * p.2 :=
    (continuous_subtype_val.comp continuous_fst |>.mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hte : Measurable (triangularCoordinates F N) := (triangularCoordinates F N).continuous.measurable
  rw [he, lintegral_smul_measure, lintegral_map hf hmulK]
  change (c : ℝ≥0∞) * _ = (c : ℝ≥0∞) * _
  congr 1
  have hinner : Measurable fun g : Langlands.GeneralLinear N F =>
      ∫⁻ k : unitaryCompact F N, f (g * k.val) ∂μK := by
    have : Measurable fun p : Langlands.GeneralLinear N F × unitaryCompact F N => f (p.1 * p.2.val) :=
      hf.comp (measurable_fst.mul (measurable_subtype_coe.comp measurable_snd))
    exact this.lintegral_prod_right'
  rw [lintegral_prod (fun p : upperTriangularSubgroup N F × unitaryCompact F N =>
    f ((p.1 : Langlands.GeneralLinear N F) * p.2)) (hf.comp hmulK).aemeasurable]
  show ∫⁻ q : upperTriangularSubgroup N F, ∫⁻ k : unitaryCompact F N,
      f ((q : Langlands.GeneralLinear N F) * k.val) ∂μK ∂μB = _
  rw [lintegral_map (f := fun q : upperTriangularSubgroup N F => ∫⁻ k : unitaryCompact F N,
      f ((q : Langlands.GeneralLinear N F) * k.val) ∂μK) (hinner.comp measurable_subtype_coe) hte]
  have hmeas2 : Measurable fun p : (Fin N → Fˣ) × upperUnipotent N F =>
      ∫⁻ k : unitaryCompact F N, f (((triangularCoordinates F N p : upperTriangularSubgroup N F) :
        Langlands.GeneralLinear N F) * k.val) ∂μK :=
    hinner.comp (measurable_subtype_coe.comp hte)
  rw [lintegral_prod (fun p : (Fin N → Fˣ) × upperUnipotent N F =>
    ∫⁻ k : unitaryCompact F N, f (((triangularCoordinates F N p : upperTriangularSubgroup N F) :
      Langlands.GeneralLinear N F) * k.val) ∂μK) hmeas2.aemeasurable]
  refine lintegral_congr fun d => ?_
  have hφ : Measurable fun n : Langlands.GeneralLinear N F =>
      ∫⁻ k : unitaryCompact F N, f (diagonalMatrixUnits F d * n * k.val) ∂μK :=
    hinner.comp (measurable_const_mul _)
  have hpt : ∀ u : upperUnipotent N F,
      ((triangularCoordinates F N (d, u) : upperTriangularSubgroup N F) : Langlands.GeneralLinear N F) =
        diagonalMatrixUnits F d * u.val := fun u => triangularCoordinates_apply F N (d, u)
  simp_rw [hpt]
  have hcontZ : Continuous fun z : BlockUnipotentEntries A → F =>
      A.leviEmbedding F (blockUnipotent A z) := by
    refine (A.leviEmbeddingContinuous F).continuous.comp (continuous_pi fun i => ?_)
    exact (continuous_scalarRadicalPattern (singletons (A.size i)) (fun _ => True)).comp
      (continuous_pi fun q => continuous_apply _)
  have hcontX := continuous_scalarRadicalPattern (F := F) A (fun _ => True)
  have hprodm : Measurable fun p : (BlockUnipotentEntries A → F) ×
      (A.RadicalPatternEntries (fun _ => True) → F) =>
      A.leviEmbedding F (blockUnipotent A p.1) * scalarRadicalPattern A (fun _ => True) p.2 :=
    ((hcontZ.comp continuous_fst).mul (hcontX.comp continuous_snd)).measurable
  calc
    ∫⁻ u : upperUnipotent N F, ∫⁻ k : unitaryCompact F N,
        f (diagonalMatrixUnits F d * u.val * k.val) ∂μK ∂μU
        = ∫⁻ n, ∫⁻ k : unitaryCompact F N, f (diagonalMatrixUnits F d * n * k.val) ∂μK
            ∂(μU.map Subtype.val) := (lintegral_map hφ measurable_subtype_coe).symm
    _ = ∫⁻ n, ∫⁻ k : unitaryCompact F N, f (diagonalMatrixUnits F d * n * k.val) ∂μK
            ∂(((Measure.pi fun _ : BlockUnipotentEntries A => μ).prod
              (Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)).map
              (fun p => A.leviEmbedding F (blockUnipotent A p.1) *
                scalarRadicalPattern A (fun _ => True) p.2)) := by
      rw [map_upperRadicalMeasure_val, map_blockUnipotent_mul_radical]
    _ = _ := by
      rw [lintegral_map hφ hprodm, lintegral_prod (fun p : (BlockUnipotentEntries A → F) ×
        (A.RadicalPatternEntries (fun _ => True) → F) =>
          ∫⁻ k : unitaryCompact F N, f (diagonalMatrixUnits F d *
            (A.leviEmbedding F (blockUnipotent A p.1) * scalarRadicalPattern A (fun _ => True) p.2) *
              k.val) ∂μK) (hφ.comp hprodm).aemeasurable]
      refine lintegral_congr fun z => lintegral_congr fun x => ?_
      simp only [mul_assoc]

end Langlands.NormalizedIntertwining.Archimedean
