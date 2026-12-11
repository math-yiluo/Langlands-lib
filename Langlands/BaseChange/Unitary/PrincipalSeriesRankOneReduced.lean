import Langlands.BaseChange.Unitary.PrincipalSeriesIntertwiningCovariance
import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne

/-!
# The reduced rank-one spherical intertwining integral

Let `B` be Borel data with the Iwasawa decomposition and let `s` be a Weyl representative whose
intertwining radical `U_s` is a copy of the additive group of a nonarchimedean local field `L`:
`e : L ≃ₜ U_s` is additive-to-multiplicative and `e(a) ∈ K` exactly when `a` is integral.
Suppose that the spherical function `φ_χ` takes the value `(q_L⁻¹ z)^k` at `s⁻¹ e(a)` when
`ord a = -k < 0`, where `q_L` is the residue cardinality of `L` and `‖z‖ < 1`.
Then `∫_{U_s} φ_χ(s⁻¹ x) dx = (1 - q_L⁻¹ z) / (1 - z)` for the Haar measure giving `U_s ∩ K`
volume one (`IsIwasawa.rankOneReduced_integral`). Together with the covariance of the
intertwining integral this gives `HasSphericalIntegral s χ ((1 - q_L⁻¹ z) / (1 - z))`
(`IsIwasawa.hasSphericalIntegral_rankOneReduced`): Casselman's rank-one factor for a reduced
root (Casselman, *The unramified principal series of p-adic groups I. The spherical function*,
Compositio Math. 40 (1980), §3).
-/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl

universe u v

namespace PrincipalSeries

attribute [local instance] subgroupMeasurableSpace

namespace BorelData

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {B : BorelData G}

omit [LocallyCompactSpace G] in
/-- Transport of a Haar measure on a subgroup to an additive group along a homeomorphism that
turns addition into multiplication. -/
theorem isAddHaarMeasure_map_symm {L : Type v} [AddGroup L] [TopologicalSpace L]
    [ContinuousAdd L] [MeasurableSpace L] [BorelSpace L] {H : Subgroup G} (μ : Measure H)
    [μ.IsHaarMeasure]
    (e : L ≃ₜ H) (he : ∀ a b, e (a + b) = e a * e b) : (μ.map e.symm).IsAddHaarMeasure where
  toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map μ e.symm
  toIsAddLeftInvariant := ⟨fun a => by
    rw [Measure.map_map (measurable_const_add a) e.symm.measurable]
    have hcomp : ((a + ·) ∘ e.symm : H → L) = e.symm ∘ (e a * ·) := by
      funext y
      apply e.injective
      simp only [Function.comp_apply, Homeomorph.apply_symm_apply, he]
    rw [hcomp, ← Measure.map_map e.symm.measurable (measurable_const_mul _),
      map_mul_left_eq_self]⟩
  toIsOpenPosMeasure := e.symm.continuous.isOpenPosMeasure_map e.symm.surjective

namespace IsIwasawa

variable (hB : B.IsIwasawa)
include hB

/-- **The reduced rank-one integral.** -/
theorem rankOneReduced_integral {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (e : L ≃ₜ B.intertwiningRadical s) (he : ∀ a b, e (a + b) = e a * e b)
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ (ValuativeRel.valuation L).integer)
    {z : ℂ} (hz : ‖z‖ < 1)
    (hval : ∀ (a : L) (k : ℕ), FML.ord L a = ((-((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) →
      hB.iwasawaFunction (sphericalCharacter χ) ((s.element : G)⁻¹ * e a) =
        ((LocalField.residueCardinality L : ℂ) ^ (k + 1))⁻¹ * z ^ (k + 1)) :
    Integrable (hB.sphericalIntegrand s χ 1) (radicalHaar s) ∧
      ∫ x, hB.sphericalIntegrand s χ 1 x ∂(radicalHaar s) =
        (1 - (LocalField.residueCardinality L : ℂ)⁻¹ * z) / (1 - z) := by
  let _ : MeasurableSpace L := _root_.borel L
  have : BorelSpace L := ⟨rfl⟩
  have hHs := B.isClosed_intertwiningRadical s
  have := locallyCompactSpace_of_isClosed hHs
  have hν : ((radicalHaar s).map e.symm).IsAddHaarMeasure :=
    isAddHaarMeasure_map_symm (radicalHaar s) e he
  set ν := (radicalHaar s).map e.symm with hνdef
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hμν : radicalHaar s = ν.map e := by
    rw [hνdef, Measure.map_map e.measurable e.symm.measurable, Homeomorph.self_comp_symm,
      Measure.map_id]
  set φ : L → ℂ := fun a => hB.sphericalIntegrand s χ 1 (e a) with hφdef
  have hint_eq : ∫ x, hB.sphericalIntegrand s χ 1 x ∂(radicalHaar s) = ∫ a, φ a ∂ν := by
    rw [hμν, hemb.integral_map]
  have hint_iff : Integrable (hB.sphericalIntegrand s χ 1) (radicalHaar s) ↔
      Integrable φ ν := by
    rw [hμν, hemb.integrable_map_iff]
    rfl
  set O : Set L := ((ValuativeRel.valuation L).integer : Set L) with hOdef
  have hOmeas : MeasurableSet O :=
    (Valuation.isOpen_integer (v := ValuativeRel.valuation L)).measurableSet
  have hνO : ν O = 1 := by
    rw [hνdef, Measure.map_apply e.symm.measurable hOmeas]
    have hpre : e.symm ⁻¹' O =
        {x : B.intertwiningRadical s | (x : G) ∈ B.level.subgroup} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hOdef, SetLike.mem_coe]
      rw [← heK, Homeomorph.apply_symm_apply]
    rw [hpre]
    exact levelHaarOn_level B.level hHs
  have hπ : FML.ord L ((Units.mk0 (LocalField.uniformizer L)
      (LocalField.uniformizer_ne_zero L) : Lˣ) : L) = 1 :=
    LocalField.ord_uniformizer L
  have hν1 : φ = fun a => hB.iwasawaFunction (sphericalCharacter χ)
      ((s.element : G)⁻¹ * e a) := by
    funext a
    simp only [hφdef, sphericalIntegrand, mul_one]
  have h0 : ∀ c, (0 : WithTop ℤ) ≤ FML.ord L c → φ c = 1 := by
    intro c hc
    simp only [hν1]
    have hk : (s.element : G)⁻¹ * e c ∈ B.level.subgroup :=
      B.level.subgroup.mul_mem (B.level.subgroup.inv_mem s.mem_level)
        ((heK c).mpr ((FML.ord_nonneg_iff_mem_integer L c).mp hc))
    have h := hB.iwasawaFunction_mul_level (sphericalCharacter χ)
      (fun _ hm => sphericalCharacter_eq_one χ hm) 1 hk
    rw [one_mul] at h
    rw [h, hB.iwasawaFunction_one _ (fun _ hm => sphericalCharacter_eq_one χ hm)]
  have hj : ∀ (c : L) (j : ℕ),
      FML.ord L c = ((-((1 * (j + 1) : ℕ) : ℤ) : ℤ) : WithTop ℤ) →
      φ c = ((((GeneralLinear.PositiveSpherical.residueUnit L : ℝ≥0) : ℂ) ^ (1 * (j + 1)))⁻¹ *
        z ^ (j + 1) * 1) := by
    intro c j hc
    rw [one_mul] at hc ⊢
    simp only [hν1]
    rw [hval c j hc, mul_one]
    congr 3
  have hval_int := KazhdanPatterson.integral_eq_of_shell hπ ν one_pos φ 1 z hz h0
    (fun c e _ _ hnd => absurd (one_dvd e) (by exact_mod_cast hnd)) hj
  rw [hνO, ENNReal.toReal_one, Complex.ofReal_one, one_mul, mul_one] at hval_int
  have hval_int' : ∫ a, φ a ∂ν =
      (1 - (LocalField.residueCardinality L : ℂ)⁻¹ * z) / (1 - z) := by
    rw [hval_int]
    congr 3
  have hq : (1 : ℝ) < LocalField.residueCardinality L := by
    exact_mod_cast LocalField.residueCardinality_gt_one L
  have hne : (1 - (LocalField.residueCardinality L : ℂ)⁻¹ * z) / (1 - z) ≠ 0 := by
    have h1 : (1 : ℂ) - (LocalField.residueCardinality L : ℂ)⁻¹ * z ≠ 0 := by
      intro h
      have h' : ‖(LocalField.residueCardinality L : ℂ)⁻¹ * z‖ = 1 := by
        rw [← sub_eq_zero.mp h, norm_one]
      rw [norm_mul, norm_inv, Complex.norm_natCast] at h'
      have : ‖z‖ = LocalField.residueCardinality L := by
        field_simp at h'
        linarith
      linarith
    have h2 : (1 : ℂ) - z ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at hz
      exact lt_irrefl _ hz
    exact div_ne_zero h1 h2
  refine ⟨hint_iff.mpr (Integrable.of_integral_ne_zero (hval_int' ▸ hne)), ?_⟩
  rw [hint_eq, hval_int']

/-- The shell values of `φ_{|χ|}`: if `φ_χ(s⁻¹ e(a)) = (q_L⁻¹ z)^k` on the shell `ord a = -k`,
then `φ_{|χ|}(s⁻¹ e(a)) = (q_L⁻¹ ‖z‖)^k` there, since `φ_{|χ|} = |φ_χ|`. -/
theorem rankOneReduced_shell_abs {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (e : L ≃ₜ B.intertwiningRadical s) {z : ℂ}
    (hval : ∀ (a : L) (k : ℕ), FML.ord L a = ((-((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) →
      hB.iwasawaFunction (sphericalCharacter χ) ((s.element : G)⁻¹ * e a) =
        ((LocalField.residueCardinality L : ℂ) ^ (k + 1))⁻¹ * z ^ (k + 1)) :
    ∀ (a : L) (k : ℕ), FML.ord L a = ((-((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) →
      hB.iwasawaFunction (sphericalCharacter χ.abs) ((s.element : G)⁻¹ * e a) =
        ((LocalField.residueCardinality L : ℂ) ^ (k + 1))⁻¹ * ((‖z‖ : ℝ) : ℂ) ^ (k + 1) := by
  intro a k ha
  rw [sphericalCharacter_abs, iwasawaFunction_absHom, hval a k ha, norm_mul, norm_inv,
    norm_pow, norm_pow, Complex.norm_natCast]
  push_cast
  rfl

/-- **Casselman's rank-one factor for a reduced root.** Under the hypotheses of
`rankOneReduced_integral` and the covariance hypotheses of `hasSphericalIntegral_of_covariant`,
the spherical intertwining integral along `s` has constant `(1 - q_L⁻¹ z) / (1 - z)`. -/
theorem hasSphericalIntegral_rankOneReduced
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (N : Subgroup G)
    (hdec : ∀ u ∈ B.borel.U, ∃ v ∈ N, ∃ c ∈ B.intertwiningRadical s, u = v * c)
    (hconj : ∀ x ∈ B.intertwiningRadical s, ∀ v ∈ N,
      (s.element : G)⁻¹ * (x * v * x⁻¹) * s.element ∈ B.borel.U)
    (hUn : Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical s))
    (e : L ≃ₜ B.intertwiningRadical s) (he : ∀ a b, e (a + b) = e a * e b)
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ (ValuativeRel.valuation L).integer)
    {z : ℂ} (hz : ‖z‖ < 1)
    (hval : ∀ (a : L) (k : ℕ), FML.ord L a = ((-((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) →
      hB.iwasawaFunction (sphericalCharacter χ) ((s.element : G)⁻¹ * e a) =
        ((LocalField.residueCardinality L : ℂ) ^ (k + 1))⁻¹ * z ^ (k + 1)) :
    hB.HasSphericalIntegral s χ ((1 - (LocalField.residueCardinality L : ℂ)⁻¹ * z) / (1 - z)) := by
  obtain ⟨h1, hv⟩ := hB.rankOneReduced_integral s χ e he heK hz hval
  rw [← hv]
  exact hB.hasSphericalIntegral_of_covariant hMop s χ hδ N hdec hconj hUn h1

/-- The `|χ|` companion of `hasSphericalIntegral_rankOneReduced`, with constant
`(1 - q_L⁻¹ ‖z‖) / (1 - ‖z‖)`. -/
theorem hasSphericalIntegral_rankOneReduced_abs
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (N : Subgroup G)
    (hdec : ∀ u ∈ B.borel.U, ∃ v ∈ N, ∃ c ∈ B.intertwiningRadical s, u = v * c)
    (hconj : ∀ x ∈ B.intertwiningRadical s, ∀ v ∈ N,
      (s.element : G)⁻¹ * (x * v * x⁻¹) * s.element ∈ B.borel.U)
    (hUn : Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical s))
    (e : L ≃ₜ B.intertwiningRadical s) (he : ∀ a b, e (a + b) = e a * e b)
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ (ValuativeRel.valuation L).integer)
    {z : ℂ} (hz : ‖z‖ < 1)
    (hval : ∀ (a : L) (k : ℕ), FML.ord L a = ((-((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) →
      hB.iwasawaFunction (sphericalCharacter χ) ((s.element : G)⁻¹ * e a) =
        ((LocalField.residueCardinality L : ℂ) ^ (k + 1))⁻¹ * z ^ (k + 1)) :
    hB.HasSphericalIntegral s χ.abs
      ((1 - (LocalField.residueCardinality L : ℂ)⁻¹ * ((‖z‖ : ℝ) : ℂ)) /
        (1 - ((‖z‖ : ℝ) : ℂ))) :=
  hB.hasSphericalIntegral_rankOneReduced hMop s χ.abs hδ N hdec hconj hUn e he heK
    (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_norm])
    (hB.rankOneReduced_shell_abs s χ e hval)

end IsIwasawa

end BorelData

end PrincipalSeries

end Langlands.BaseChange.Unitary
