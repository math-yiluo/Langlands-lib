import Langlands.Analysis.Local.QuotientCosetVolume
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Shimura.PEL.HarrisKottwitzRegularOrbitMeasures
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels

/-! # Real and finite factors of the reference covolume -/

noncomputable section

open MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzGlobal

open AlgebraInvolution

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicBorel

private local instance {B : Type} [Ring B] [Algebra ℚ B] (τ : AlgebraInvolution ℚ B) :
    BorelSpace τ.FiniteAdelicPoints := ⟨rfl⟩

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  (τ : AlgebraInvolution ℚ B)

/-- Compatibility with counting on the rational finite diagonal forces that diagonal
to be discrete. -/
private theorem discreteTopology_finiteDiagonal_of_compatible (μF : Measure τ.FiniteAdelicPoints)
    [μF.IsHaarMeasure] (Q : FiniteCentralizerQuotient τ μF) :
    DiscreteTopology τ.finiteAdelicDiagonal.range := by
  let Δ := τ.finiteAdelicDiagonal.range
  let : T2Space (FiniteAdeles ℚ) := t2Space_finiteAdeles ℚ
  let : T2Space τ.FiniteAdelicPoints := τ.points_t2Space _
  let U : CompactOpenLevel (MulOpposite τ.FiniteAdelicPoints) := Classical.choice inferInstance
  let K := CompactOpenLevel.inverseOpposite U
  let S := conjugateIntersection Δ K.subgroup (1 : τ.FiniteAdelicPoints)
  have hK : IsOpen (K.subgroup : Set τ.FiniteAdelicPoints) := K.openSubgroup.isOpen
  have hS : IsOpen S := by
    simpa [S, conjugateIntersection, Set.preimage] using hK.preimage
      (continuous_subtype_val : Continuous ((↑) : Δ → τ.FiniteAdelicPoints))
  have h1 : (1 : Δ) ∈ S := by simp [S, conjugateIntersection]
  have hvol := measureReal_conjugateIntersection_mul_cosetImage Δ μF Measure.count
    Q.compatible hK K.isCompact (1 : τ.FiniteAdelicPoints)
  have hpos : 0 < μF.real (cosetSet K.subgroup (1 : τ.FiniteAdelicPoints)) := by
    apply ENNReal.toReal_pos ((isOpen_cosetSet hK 1).measure_ne_zero μF ?_)
      (isCompact_cosetSet K.isCompact 1).measure_lt_top.ne
    exact ⟨1, by simp [cosetSet]⟩
  have hfin : S.Finite := (Measure.count_apply_lt_top' hS.measurableSet).1 <|
    lt_top_iff_ne_top.mpr fun h => by
      change (Measure.count : Measure Δ).real S * Q.measure.real (cosetImage Δ K.subgroup 1) =
        μF.real (cosetSet K.subgroup 1) at hvol
      rw [measureReal_def, h, ENNReal.toReal_top, zero_mul] at hvol
      exact hpos.ne' hvol.symm
  have heq : S \ (S \ ({1} : Set Δ)) = {1} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hn
      exact hx.2 ⟨hx.1, hn⟩
    · rintro rfl
      exact ⟨h1, fun h => h.2 rfl⟩
  rw [discreteTopology_iff_isOpen_singleton_one, ← heq]
  exact hS.sdiff (hfin.subset Set.sdiff_subset).isClosed

/-- When a counting-normalized finite adelic quotient is given, the compatible
adelic slice covolume factors into the real mass and that finite covolume. -/
theorem sliceCovolume_eq_real_mul_finite_of_compatible [Nontrivial B]
    (μR : Measure τ.realSlice) (μF : Measure τ.FiniteAdelicPoints)
    [μR.IsHaarMeasure] [μF.IsHaarMeasure] (ν : Measure (LeftQuotient τ.rationalSliceSubgroup))
    (Q : FiniteCentralizerQuotient τ μF)
    (hν : IsCompatible τ.rationalSliceSubgroup (sliceProductMeasure τ μR μF)
      Measure.count ν) :
    ν Set.univ = μR Set.univ * Q.measure Set.univ := by
  let Λ := τ.rationalSliceSubgroup
  let Δ := τ.finiteAdelicDiagonal.range
  let : T2Space (FiniteAdeles ℚ) := t2Space_finiteAdeles ℚ
  let : T2Space τ.SlicePoints := τ.slicePoints_t2Space
  let : T2Space τ.FiniteAdelicPoints := τ.points_t2Space _
  let : LocallyCompactSpace τ.SlicePoints := τ.slicePoints_locallyCompactSpace
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology τ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology τ (FiniteAdeles ℚ)
  let : SecondCountableTopology τ.realSlice := KottwitzReal.secondCountableTopology_normOne τ
  let : SecondCountableTopology τ.SlicePoints :=
    inferInstanceAs (SecondCountableTopology (τ.realSlice × τ.FiniteAdelicPoints))
  let : (sliceProductMeasure τ μR μF).IsHaarMeasure :=
    (isSliceProductHaar_sliceProductMeasure τ μR μF).haar
  let : DiscreteTopology Λ :=
    SetLike.isDiscrete_iff_discreteTopology.mp τ.isDiscrete_rationalSliceSubgroup
  let : DiscreteTopology Δ := discreteTopology_finiteDiagonal_of_compatible τ μF Q
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Λ) :=
    ⟨fun _ hC => Measure.count_apply_lt_top.mpr hC.finite_of_discrete⟩
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Δ) :=
    ⟨fun _ hC => Measure.count_apply_lt_top.mpr hC.finite_of_discrete⟩
  let : (Measure.count : Measure Δ).IsOpenPosMeasure :=
    ⟨fun _ _ h => Measure.count_ne_zero h⟩
  let v : FinitePlace ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  let : Nontrivial (FiniteAdeles ℚ) := (finiteEvaluation v).toRingHom.domain_nontrivial
  let proj : τ.SlicePoints →* τ.FiniteAdelicPoints := MonoidHom.snd _ _
  let π : Λ → Δ := fun x => ⟨proj x.val, by
    obtain ⟨a, ha⟩ := x.property
    exact ⟨a, congrArg proj ha⟩⟩
  have hπ : Function.Bijective π := by
    constructor
    · rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩ h
      have heq : τ.diagonalPoints (FiniteAdeles ℚ) a = τ.diagonalPoints (FiniteAdeles ℚ) b :=
        congrArg Subtype.val h
      rw [τ.diagonalPoints_injective (FiniteAdeles ℚ) heq]
    · rintro ⟨_, ⟨a, rfl⟩⟩
      exact ⟨⟨τ.rationalSlicePoint a, ⟨a, rfl⟩⟩, rfl⟩
  let e := Equiv.ofBijective π hπ
  have hΔ : IsClosed (Δ : Set τ.FiniteAdelicPoints) := Subgroup.isClosed_of_discreteTopology
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction Δ hΔ Measure.count
  let f : τ.FiniteAdelicPoints → ℝ≥0∞ := fun x => ρ x
  change IsNormalizingFunction Δ Measure.count f at hρ
  let ρprod : τ.SlicePoints → ℝ≥0∞ := f ∘ proj
  have hproj : Continuous (proj : τ.SlicePoints → τ.FiniteAdelicPoints) := continuous_snd
  have hρprod : IsNormalizingFunction Λ Measure.count ρprod := by
    refine (isNormalizingFunction_count_iff Λ ρprod).2
      ⟨hρ.measurable.comp hproj.measurable, fun g => ?_⟩
    calc
      (∑' x : Λ, ρprod (x.val * g)) = ∑' x : Δ, f (x.val * proj g) :=
        e.tsum_eq (fun x : Δ => f (x.val * proj g))
      _ = 1 := ((isNormalizingFunction_count_iff Δ f).1 hρ).2 (proj g)
  have hmΛ : ν Set.univ = ∫⁻ x, ρprod x ∂(sliceProductMeasure τ μR μF) := by
    rw [hν.eq_map_withDensity τ.isClosed_rationalSliceSubgroup hρprod,
      Measure.map_apply (f := leftQuotientMap Λ) continuous_quotient_mk'.measurable
        MeasurableSet.univ]
    simp [withDensity_apply]
  have hmΔ : Q.measure Set.univ = ∫⁻ x, f x ∂μF := by
    rw [Q.compatible.eq_map_withDensity hΔ hρ,
      Measure.map_apply (f := leftQuotientMap Δ) continuous_quotient_mk'.measurable
        MeasurableSet.univ]
    simp [withDensity_apply]
  let i : τ.realSlice × τ.FiniteAdelicPoints ≃ₜ* τ.SlicePoints := ContinuousMulEquiv.refl _
  have hi : Measurable (i : τ.realSlice × τ.FiniteAdelicPoints → τ.SlicePoints) :=
    i.continuous.measurable
  rw [hmΛ, hmΔ]
  calc
    (∫⁻ x, ρprod x ∂(sliceProductMeasure τ μR μF)) =
        ∫⁻ x : τ.realSlice × τ.FiniteAdelicPoints, f x.2 ∂(μR.prod μF) :=
      lintegral_map (μ := μR.prod μF) hρprod.measurable hi
    _ = ∫⁻ _, (∫⁻ x, f x ∂μF) ∂μR :=
      lintegral_prod (fun x => f x.2) (hρ.measurable.comp measurable_snd).aemeasurable
    _ = μR Set.univ * ∫⁻ x, f x ∂μF := by simp only [lintegral_const, mul_comm]

end Langlands.Shimura.KottwitzGlobal
