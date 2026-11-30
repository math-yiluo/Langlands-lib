import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BaseChange.WeylTorusAffineHaar
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.UnipotentHeightIntegrability
import Langlands.LocalField.FiniteExtension
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! # Inverse powers of the logarithmic matrix height on a rational maximal torus -/

noncomputable section

namespace Langlands.BaseChange.WeylTorus

open HarishChandraSchwartz JacquetLanglands Matrix MeasureTheory Set
open scoped ENNReal

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

private theorem continuous_matrixHeight (hn : 0 < n) : Continuous (matrixHeight F n) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
  have h : Continuous (fun g : GeneralLinear n F => BaseChange.entryNorm F n g.val) := by
    have heq (g : GeneralLinear n F) :
        BaseChange.entryNorm F n g.val = HarishChandraSchwartz.entryNorm g.val :=
      le_antisymm (BaseChange.entryNorm_le (HarishChandraSchwartz.entryNorm_nonneg _) fun i j =>
        norm_le_entryNorm g.val i j)
        (HarishChandraSchwartz.entryNorm_le fun i j => le_entryNorm g.val i j)
    simp_rw [heq]
    exact HarishChandraSchwartz.continuous_entryNorm_comp fun i j =>
      (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
        (Units.continuous_val.matrix_elem i j)
  exact (h.max (h.comp continuous_inv)).log fun g =>
    (zero_lt_one.trans_le (one_le_max_entryNorm hn g)).ne'

private theorem matrixHeight_inv (g : GeneralLinear n F) :
    matrixHeight F n g⁻¹ = matrixHeight F n g := by
  simp only [matrixHeight, inv_inv, max_comm]

private theorem le_entryNorm_of_mul_eq_smul {A p : Matrix (Fin n) (Fin n) F}
    (hp : p ≠ 0) (hn : 0 < n) {a : F} (h : A * p = a • p) :
    LocalField.residueNormalizedAbsoluteValue F a ≤ BaseChange.entryNorm F n A := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let absF := LocalField.residueNormalizedAbsoluteValue F
  obtain ⟨ij, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ij : Fin n × Fin n => absF (p ij.1 ij.2)) Finset.univ_nonempty
  have hpos : 0 < absF (p ij.1 ij.2) := by
    by_contra! hz
    apply hp
    ext i j
    have hi : absF (p i j) ≤ 0 := (hmax (i, j) (Finset.mem_univ _)).trans hz
    exact (AbsoluteValue.eq_zero absF).mp (le_antisymm hi (absF.nonneg _))
  have hnorm : BaseChange.entryNorm F n p ≤ absF (p ij.1 ij.2) :=
    BaseChange.entryNorm_le hpos.le fun i j => hmax (i, j) (Finset.mem_univ _)
  have he := (le_entryNorm (A * p) ij.1 ij.2).trans (entryNorm_mul_le A p)
  rw [h] at he
  change absF (a * p ij.1 ij.2) ≤ _ at he
  rw [AbsoluteValue.map_mul] at he
  exact le_of_mul_le_mul_right (he.trans
    (mul_le_mul_of_nonneg_left hnorm (BaseChange.entryNorm_nonneg A))) hpos

private theorem abs_log_le_height_of_mul_eq_smul (hn : 0 < n)
    (g : GeneralLinear n F) {p : Matrix (Fin n) (Fin n) F} (hp : p ≠ 0) (a : Fˣ)
    (h : g.val * p = (a : F) • p) (hi : g⁻¹.val * p = ((a⁻¹ : Fˣ) : F) • p) :
    |Real.log (LocalField.residueNormalizedAbsoluteValue F (a : F))| ≤ matrixHeight F n g := by
  let absF := LocalField.residueNormalizedAbsoluteValue F
  have h₁ : Real.log (absF (a : F)) ≤ matrixHeight F n g :=
    Real.log_le_log (absF.pos a.ne_zero) ((le_entryNorm_of_mul_eq_smul hp hn h).trans
      (le_max_left _ _))
  have h₂ : Real.log (absF ((a⁻¹ : Fˣ) : F)) ≤ matrixHeight F n g :=
    Real.log_le_log (absF.pos a⁻¹.ne_zero) ((le_entryNorm_of_mul_eq_smul hp hn hi).trans
      (le_max_right _ _))
  rw [Units.val_inv_eq_inv_val, map_inv₀, Real.log_inv] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

private theorem hasPolynomialSublevelVolume_of_compact_cover
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (hn : 0 < n) (T : WeylTorus F n) (μ : Measure T.val) [μ.IsHaarMeasure]
    {I : Type u} [Fintype I] {c : ℝ} (hc : 0 < c)
    (K : Set T.val) (hK : IsCompact K) (z : (I → ℤ) → T.val)
    (hcov : ∀ t : T.val, ∃ k ∈ K, ∃ m, t = z m * k)
    (hcoord : ∀ m i, c * |(m i : ℝ)| ≤ matrixHeight F n (z m).val) :
    ∃ C : ℝ, HasPolynomialSublevelVolume μ (fun t : T.val => 1 + matrixHeight F n t.val)
      C (Fintype.card I) := by
  classical
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((continuous_matrixHeight hn).comp continuous_subtype_val).continuousOn
  let A := (1 + max 0 B) / c
  have hA : 0 ≤ A := div_nonneg (by positivity) hc.le
  let d := Fintype.card I
  refine ⟨(2 * A + 3) ^ d * (μ K).toReal, fun R hR => ?_⟩
  let N := ⌈A * R⌉₊
  let Box := I → ↥(Finset.Icc (-(N : ℤ)) (N : ℤ))
  let : Fintype Box := by dsimp [Box]; infer_instance
  let W (m : Box) : Set T.val := (fun t => (z fun i => (m i).val)⁻¹ * t) ⁻¹' K
  have hVol (m : Box) : μ (W m) = μ K := measure_preimage_mul μ _ _
  have hSub : {t : T.val | 1 + matrixHeight F n t.val ≤ R} ⊆ ⋃ m : Box, W m := by
    intro t ht
    obtain ⟨k, hk, m, hm⟩ := hcov t
    have htk : matrixHeight F n (z m).val ≤ matrixHeight F n t.val + matrixHeight F n k.val := by
      have heq : z m = t * k⁻¹ := by rw [hm, mul_inv_cancel_right]
      rw [heq]
      exact (matrixHeight_mul_le t.val k.val⁻¹).trans_eq (by rw [matrixHeight_inv])
    have hkB : matrixHeight F n k.val ≤ max 0 B := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (matrixHeight_nonneg k.val)] using
        (hB k hk).trans (le_max_right 0 B)
    have hmi (i : I) : |(m i : ℝ)| ≤ (N : ℝ) := by
      have hRi := mul_nonneg (sub_nonneg.mpr hR) (le_max_left 0 B)
      change 1 + matrixHeight F n t.val ≤ R at ht
      calc
        _ ≤ ((1 + max 0 B) * R) / c := by
          rw [le_div_iff₀ hc, mul_comm _ c]
          nlinarith only [hcoord m i, htk, hkB, ht, hRi]
        _ = A * R := by dsimp [A]; ring
        _ ≤ _ := Nat.le_ceil _
    let b : Box := fun i => ⟨m i, Finset.mem_Icc.mpr (by
      obtain ⟨hl, hu⟩ := abs_le.mp (hmi i)
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩)⟩
    refine mem_iUnion.mpr ⟨b, ?_⟩
    change (z m)⁻¹ * t ∈ K
    rwa [hm, inv_mul_cancel_left]
  have hBox : Fintype.card Box = (2 * N + 1) ^ d := by
    rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc]
    congr 1
    omega
  have hCard : (Fintype.card Box : ℝ) ≤ ((2 * A + 3) * R) ^ d := by
    rw [hBox, Nat.cast_pow, Nat.cast_add, Nat.cast_mul]
    apply pow_le_pow_left₀ (by positivity)
    have hN := Nat.ceil_lt_add_one (mul_nonneg hA (zero_le_one.trans hR))
    norm_num
    linarith
  calc
    μ {t : T.val | 1 + matrixHeight F n t.val ≤ R} ≤ ∑' m : Box, μ (W m) :=
      (measure_mono hSub).trans (measure_iUnion_le W)
    _ = (Fintype.card Box : ℝ≥0∞) * μ K := by
      simp only [hVol, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (((2 * A + 3) * R) ^ d) * μ K := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCard) _
    _ = ENNReal.ofReal (((2 * A + 3) ^ d * (μ K).toReal) * R ^ d) := by
      rw [mul_pow, mul_right_comm _ (μ K).toReal (R ^ d),
        ENNReal.ofReal_mul (q := (μ K).toReal) (by positivity),
        ENNReal.ofReal_toReal hK.measure_ne_top]

private theorem exists_compact_power_representatives
    (F : Type u) [NontriviallyNormedField F] [ProperSpace F]
    (E : Type u) [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
    (π : Fˣ) (hπ : 1 < ‖(π : F)‖) :
    ∃ S : Set Eˣ, IsCompact S ∧ ∀ x : Eˣ, ∃ m : ℤ, ∃ s ∈ S,
      x = Units.map (algebraMap F E).toMonoidHom (π ^ m) * s := by
  have : ProperSpace E := FiniteDimensional.proper F E
  let r : ℝ := 1 / ‖(π : F)‖
  have hr : 0 < r := one_div_pos.mpr (zero_lt_one.trans hπ)
  let A := Metric.closedBall (0 : E) 1 ∩ {y : E | r ≤ ‖y‖}
  have hA : IsCompact A :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  let S := (Units.val : Eˣ → E) ⁻¹' A
  have hS : IsCompact S := by
    apply Units.isOpenEmbedding_val.isInducing.isCompact_preimage' hA
    intro y hy
    exact ⟨Units.mk0 y (norm_pos_iff.mp (hr.trans_le hy.2)), rfl⟩
  refine ⟨S, hS, fun x => ?_⟩
  obtain ⟨m, _, hlt, hge, _⟩ := rescale_to_shell_zpow hπ zero_lt_one x.ne_zero
  let j := Units.map (algebraMap F E).toMonoidHom
  let s := j (π ^ m) * x
  have hs : s ∈ S := by
    change algebraMap F E (((π ^ m : Fˣ) : F)) * (x : E) ∈ A
    rw [← Algebra.smul_def, Units.val_zpow_eq_zpow_val]
    exact ⟨mem_closedBall_zero_iff.mpr hlt.le, hge⟩
  refine ⟨-m, s, hs, ?_⟩
  change x = j (π ^ (-m)) * (j (π ^ m) * x)
  rw [_root_.zpow_neg, map_inv, inv_mul_cancel_left]

private def charpolyAlgebraEquivCentralizer {γ : GeneralLinear n F}
    (hγ : IsRegularSemisimple γ) : AdjoinRoot γ.val.charpoly ≃ₐ[F] weylTorusAlgebra γ := by
  obtain ⟨_, _, hinj, hmem⟩ := regularMatrixCentralizerAlgebra F n γ.val hγ
  let f := charpolyRootEvaluation γ.val
  have hrange (a : Matrix (Fin n) (Fin n) F) : a ∈ range f ↔ a ∈ weylTorusAlgebra γ := by
    simp only [f, hmem, Subalgebra.mem_centralizer_iff, mem_singleton_iff, forall_eq]
    exact ⟨fun h => h.eq.symm, fun h => h.symm⟩
  let e := f.codRestrict (weylTorusAlgebra γ) fun a => (hrange _).mp ⟨a, rfl⟩
  exact AlgEquiv.ofBijective e
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun a =>
      let ⟨b, hb⟩ := (hrange a.val).mpr a.property
      ⟨b, Subtype.ext hb⟩⟩

private theorem exists_compact_scalar_cover (hn : 0 < n) (T : WeylTorus F n) :
    ∃ (I : Type u) (_ : Fintype I) (c : ℝ), 0 < c ∧
      ∃ (K : Set T.val), IsCompact K ∧ ∃ z : (I → ℤ) → T.val,
        (∀ t : T.val, ∃ k ∈ K, ∃ m, t = z m * k) ∧
        ∀ m i, c * |(m i : ℝ)| ≤ matrixHeight F n (z m).val := by
  classical
  obtain ⟨γ, hγ, hT⟩ := T.property
  have hEtale := (regularMatrixCentralizerAlgebra F n γ.val hγ).1
  obtain ⟨I, hI, E, hField, hAlgebra, d₀, hE⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod F (AdjoinRoot γ.val.charpoly)).mp hEtale
  let : Fintype I := Fintype.ofFinite I
  let d := d₀.symm.trans (charpolyAlgebraEquivCentralizer hγ)
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let _ (i : I) : Module.Finite F (E i) := (hE i).1
  let _ (i : I) : NontriviallyNormedField (E i) := LocalField.FiniteExtension.normedField F (E i)
  let _ (i : I) : TopologicalSpace (E i) :=
    (LocalField.FiniteExtension.normedField F (E i)).toUniformSpace.toTopologicalSpace
  let _ (i : I) : NormedAlgebra F (E i) := LocalField.FiniteExtension.normedAlgebra F (E i)
  let _ (i : I) : IsModuleTopology F (E i) := isModuleTopologyOfFiniteDimensional
  let M := Matrix (Fin n) (Fin n) F
  let A := weylTorusAlgebra γ
  let : IsTopologicalRing M := Matrix.topologicalRing
  let : IsTopologicalRing A := Subring.instIsTopologicalRing A.toSubring
  let : Module.Finite F M := inferInstanceAs (Module.Finite F (Fin n → Fin n → F))
  let : Module.Finite F A := A.toSubmoduleEquiv.finiteDimensional
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  let dTop : (∀ i, E i) ≃ₜ* A :=
    { d.toRingEquiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap d.toLinearEquiv.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap d.symm.toLinearEquiv.toLinearMap }
  let e : (∀ i, (E i)ˣ) ≃ₜ* T.val :=
    (ContinuousMulEquiv.piUnits.symm.trans (Units.mapContinuousMulEquiv dTop)).trans
      (T.algebraUnitsEquiv hT)
  let φ : (∀ i, E i) →ₐ[F] M := A.val.comp d.toAlgHom
  have hEval (x : ∀ i, (E i)ˣ) : (e x).val.val = φ (fun i => (x i).val) := rfl
  obtain ⟨a, ha₀, ha⟩ := FML.ord_surjective_nonzero F (-1)
  let π := Units.mk0 a ha₀
  have hπ : 1 < ‖(π : F)‖ := by
    by_contra! h
    change ‖a‖ ≤ 1 at h
    have hv := (LocalGalois.localNormedField_le F a 1).mp (by simpa using h)
    have ho := (FML.ord_le_ord_iff F 1 a).mpr
      ((Valuation.Compatible.vle_iff_le a 1).mpr hv)
    rw [FML.ord_one, ha] at ho
    have ho' : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.mp ho
    omega
  let absF := LocalField.residueNormalizedAbsoluteValue F
  have hπAbs : 1 < absF (π : F) := by
    change 1 < LocalField.residueNormalizedAbsoluteValue F a
    rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ha]
    simpa using (show (1 : ℝ) < LocalField.residueCardinality F by
      exact_mod_cast LocalField.residueCardinality_gt_one F)
  choose S hS hCover using fun i => exists_compact_power_representatives F (E i) π hπ
  let zPi (m : I → ℤ) (i : I) := Units.map (algebraMap F (E i)).toMonoidHom (π ^ m i)
  let z (m : I → ℤ) := e (zPi m)
  refine ⟨I, inferInstance, Real.log (absF (π : F)), Real.log_pos hπAbs,
    e '' Set.pi univ S, (isCompact_univ_pi hS).image e.continuous, z, ?_, ?_⟩
  · intro t
    let x := e.symm t
    choose m s hs heq using fun i => hCover i (x i)
    refine ⟨e s, ⟨s, fun i _ => hs i, rfl⟩, m, ?_⟩
    rw [← map_mul]
    exact (e.apply_symm_apply t).symm.trans (congrArg e (funext heq))
  · intro m i
    let p := Pi.single i (1 : E i)
    have hp : φ p ≠ 0 := by
      intro h
      have h₀ : p = 0 := (Subtype.val_injective.comp d.injective)
        (show φ p = φ 0 from h.trans φ.map_zero.symm)
      exact (one_ne_zero : (1 : E i) ≠ 0) (by simpa [p] using congrFun h₀ i)
    have hsmul (x : ∀ j, (E j)ˣ) (a : Fˣ)
        (h : (x i).val = algebraMap F (E i) (a : F)) :
        (e x).val.val * φ p = (a : F) • φ p := by
      rw [hEval, ← map_mul, ← map_smul]
      congr 1
      funext j
      by_cases hji : j = i
      · subst j
        simp [p, Algebra.smul_def, h]
      · simp [p, hji]
    have hl := abs_log_le_height_of_mul_eq_smul hn (z m).val hp (π ^ m i)
      (hsmul (zPi m) _ rfl) (by
        change (e (zPi m))⁻¹.val.val * φ p = _
        rw [← map_inv e]
        exact hsmul (zPi m)⁻¹ _ (by
          rw [Pi.inv_apply]
          change (((Units.map (algebraMap F (E i)).toMonoidHom (π ^ m i))⁻¹ : (E i)ˣ) :
            E i) = _
          rw [← map_inv]
          rfl))
    change |Real.log (absF (((π ^ m i : Fˣ) : F)))| ≤ _ at hl
    rwa [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow, abs_mul,
      abs_of_pos (Real.log_pos hπAbs), mul_comm] at hl

/-- On a positive-rank rational maximal torus, the logarithmic height has polynomial
sublevel volume for every Haar measure. -/
def WeylTorusHeightVolumeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ), 0 < n →
    ∀ [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
      (T : WeylTorus F n) (μ : Measure T.val) [μ.IsHaarMeasure],
      ∃ (C : ℝ) (D : ℕ),
        HasPolynomialSublevelVolume μ (fun t : T.val => 1 + matrixHeight F n t.val) C D

theorem hasPolynomialSublevelVolume_matrixHeight : WeylTorusHeightVolumeStatement.{u} := by
  intro F _ _ _ _ n hn _ _ T μ _
  obtain ⟨I, _, c, hc, K, hK, z, hcov, hcoord⟩ := exists_compact_scalar_cover hn T
  obtain ⟨C, hC⟩ := hasPolynomialSublevelVolume_of_compact_cover hn T μ hc K hK z hcov hcoord
  exact ⟨C, Fintype.card I, hC⟩

/-- Inverse powers of one plus the logarithmic torus height are integrable for
sufficiently large exponents. -/
theorem exists_integrable_matrixHeight_rpow_neg
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (hn : 0 < n) (T : WeylTorus F n) (μ : Measure T.val) [μ.IsHaarMeasure] :
    ∃ D : ℕ, ∀ s : ℝ, (D : ℝ) < s →
      Integrable (fun t : T.val => (1 + matrixHeight F n t.val) ^ (-s)) μ := by
  obtain ⟨C, D, hV⟩ := hasPolynomialSublevelVolume_matrixHeight F n hn T μ
  refine ⟨D, fun s hs => hV.integrable_rpow_neg ?_ (fun t => ?_) hs⟩
  · exact (continuous_const.add ((continuous_matrixHeight hn).comp continuous_subtype_val)).measurable
  · exact le_add_of_nonneg_right (matrixHeight_nonneg t.val)

end Langlands.BaseChange.WeylTorus
