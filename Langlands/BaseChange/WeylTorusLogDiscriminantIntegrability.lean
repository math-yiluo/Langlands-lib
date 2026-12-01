import Langlands.BaseChange.GeneralLinearRationalMatrixHeight
import Langlands.BaseChange.GeneralLinearInverseDiscriminantLocalIntegrability
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.BaseChange.RegularCentralizerCompact
import Langlands.BaseChange.WeylTorusAffineHaar
import Langlands.BaseChange.WeylTorusHeightIntegrability
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.Analysis.Local.HomogeneousPolynomialNegativePower
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! # Logarithmic discriminant weights on a rational maximal torus -/

noncomputable section

namespace Langlands.BaseChange.WeylTorus

open HarishChandraSchwartz JacquetLanglands Matrix MeasureTheory Set
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped ENNReal NNReal Pointwise

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

private theorem entryNorm_smul_le (c : F) (A : Matrix (Fin n) (Fin n) F) :
    entryNorm F n (c • A) ≤ LocalField.residueNormalizedAbsoluteValue F c * entryNorm F n A :=
  entryNorm_le (mul_nonneg (AbsoluteValue.nonneg _ _) (entryNorm_nonneg A)) fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, AbsoluteValue.map_mul]
    exact mul_le_mul_of_nonneg_left (le_entryNorm A i j) (AbsoluteValue.nonneg _ _)

/-- The residue-normalized absolute value is a positive power of the local norm. -/
private theorem exists_abs_eq_norm_rpow (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    letI := LocalGalois.localNormedField F
    ∃ r : ℝ, 0 < r ∧ ∀ x : F, LocalField.residueNormalizedAbsoluteValue F x = ‖x‖ ^ r := by
  let := LocalGalois.localNormedField F
  obtain ⟨h₁, r, hr, h₂⟩ := Langlands.HarmonicAnalysis.haarAbsoluteValueComparison F
  exact ⟨r, hr, fun x => (h₁ x).symm.trans (h₂ x)⟩

private theorem isCompact_entryNorm_le (R : ℝ) :
    IsCompact {A : Matrix (Fin n) (Fin n) F | entryNorm F n A ≤ R} := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨r, hr, habs⟩ := exists_abs_eq_norm_rpow F
  let S : Set F := {x | LocalField.residueNormalizedAbsoluteValue F x ≤ R}
  have hS : IsCompact S := by
    have hc : IsClosed S := isClosed_le
      (Plancherel.continuous_residueNormalizedAbsoluteValue F) continuous_const
    refine (isCompact_closedBall (0 : F) (R ^ (1 / r))).of_isClosed_subset hc fun x hx => ?_
    have hx' : ‖x‖ ^ r ≤ R := (habs x).symm.trans_le hx
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = (‖x‖ ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ R ^ (1 / r) := Real.rpow_le_rpow (by positivity) hx' (by positivity)
  have heq : {A : Matrix (Fin n) (Fin n) F | entryNorm F n A ≤ R} ⊆
      Set.pi univ fun _ : Fin n => Set.pi univ fun _ : Fin n => S := by
    intro A hA i _ j _
    exact (le_entryNorm A i j).trans hA
  have hcl : IsClosed {A : Matrix (Fin n) (Fin n) F | entryNorm F n A ≤ R} := by
    by_cases hR : 0 ≤ R
    · have : {A : Matrix (Fin n) (Fin n) F | entryNorm F n A ≤ R} =
          ⋂ (i : Fin n) (j : Fin n),
            {A | LocalField.residueNormalizedAbsoluteValue F (A i j) ≤ R} := by
        ext A
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h i j => (le_entryNorm A i j).trans h, fun h => entryNorm_le hR h⟩
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
          ((continuous_apply j).comp (continuous_apply i))) continuous_const
    · have : {A : Matrix (Fin n) (Fin n) F | entryNorm F n A ≤ R} = ∅ :=
        eq_empty_of_forall_notMem fun A hA => hR ((entryNorm_nonneg A).trans hA)
      rw [this]
      exact isClosed_empty
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hS).of_isClosed_subset hcl heq

/-- Some element has residue-normalized absolute value strictly between `0` and `1`. -/
private theorem exists_abs_pos_lt_one (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃ ϖ : F, 0 < LocalField.residueNormalizedAbsoluteValue F ϖ ∧
      LocalField.residueNormalizedAbsoluteValue F ϖ < 1 := by
  obtain ⟨r, hr, habs⟩ := exists_abs_eq_norm_rpow F
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one F
  exact ⟨x, by rw [habs]; exact Real.rpow_pos_of_pos hx0 r,
    by rw [habs]; exact Real.rpow_lt_one (norm_nonneg _) hx1 hr⟩

/-- A continuous homogeneous function of degree `k` on matrices is bounded by a constant
times the `k`-th power of the largest entry absolute value. -/
private theorem exists_abs_le_entryNorm_pow (P : Matrix (Fin n) (Fin n) F → F)
    (hP : Continuous P) (k : ℕ)
    (hsmul : ∀ (c : F) (A : Matrix (Fin n) (Fin n) F), P (c • A) = c ^ k * P A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Matrix (Fin n) (Fin n) F,
      LocalField.residueNormalizedAbsoluteValue F (P A) ≤ C * entryNorm F n A ^ k := by
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := exists_abs_pos_lt_one F
  set absF := LocalField.residueNormalizedAbsoluteValue F
  have hf : Continuous fun A => absF (P A) :=
    (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp hP
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_entryNorm_le (n := n) (F := F) 1).bddAbove_image hf.continuousOn
  have hb {A : Matrix (Fin n) (Fin n) F} (hA : entryNorm F n A ≤ 1) : absF (P A) ≤ C₀ :=
    hC₀ ⟨A, hA, rfl⟩
  have h0 : entryNorm F n (0 : Matrix (Fin n) (Fin n) F) ≤ 1 :=
    entryNorm_le zero_le_one fun i j => by simp
  have hC₀0 : 0 ≤ C₀ := (AbsoluteValue.nonneg _ _).trans (hb h0)
  set a := absF ϖ
  have ha1 : 1 < a⁻¹ := (one_lt_inv₀ hϖ0).mpr hϖ1
  refine ⟨C₀ * a⁻¹ ^ k, by positivity, fun A => ?_⟩
  rcases (entryNorm_nonneg A).eq_or_lt with hA | hA
  · have hA0 : A = 0 := Matrix.ext fun i j => by
      have h := le_entryNorm A i j
      rw [← hA] at h
      exact (AbsoluteValue.nonpos_iff _).mp h
    subst hA0
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hb h0
    · have h := hsmul 0 0
      rw [smul_zero, zero_pow hk.ne', zero_mul] at h
      rw [h, map_zero]
      exact mul_nonneg (by positivity) (pow_nonneg (entryNorm_nonneg _) _)
  · obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow hA ha1
    have hm1' : a⁻¹ ^ m ≤ entryNorm F n A := hm1.le
    have hpos : 0 < a ^ (m + 1) := zpow_pos hϖ0 _
    have hcA : entryNorm F n ((ϖ ^ (m + 1)) • A) ≤ 1 := by
      refine (entryNorm_smul_le _ A).trans ?_
      rw [map_zpow₀]
      calc a ^ (m + 1) * entryNorm F n A ≤ a ^ (m + 1) * a⁻¹ ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hm2 hpos.le
        _ = 1 := by rw [_root_.inv_zpow, mul_inv_cancel₀ hpos.ne']
    have key : (a ^ (m + 1)) ^ k * absF (P A) ≤ C₀ := by
      have h := hb hcA
      rwa [hsmul, map_mul, map_pow, map_zpow₀] at h
    calc absF (P A) = ((a ^ (m + 1)) ^ k)⁻¹ * ((a ^ (m + 1)) ^ k * absF (P A)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hpos k).ne', one_mul]
      _ ≤ ((a ^ (m + 1)) ^ k)⁻¹ * C₀ :=
          mul_le_mul_of_nonneg_left key (inv_nonneg.mpr (pow_pos hpos k).le)
      _ = C₀ * (a⁻¹ * a⁻¹ ^ m) ^ k := by
          rw [← inv_pow, ← _root_.inv_zpow, zpow_add_one₀ (inv_ne_zero hϖ0.ne')]
          ring
      _ ≤ C₀ * (a⁻¹ * entryNorm F n A) ^ k := by gcongr
      _ = C₀ * a⁻¹ ^ k * entryNorm F n A ^ k := by ring

/-- The distinguished adjoint coefficient is bounded by a power of the entry norm. -/
private theorem exists_abs_adjointEta_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Matrix (Fin n) (Fin n) F,
      LocalField.residueNormalizedAbsoluteValue F (adjointEta F A) ≤
        C * entryNorm F n A ^ (Module.finrank F (Matrix (Fin n) (Fin n) F) -
          lieAlgebraRank F (Matrix (Fin n) (Fin n) F)) := by
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  exact exists_abs_le_entryNorm_pow (adjointEta F) (continuous_adjointEta F _) _
    (adjointEta_smul F)

/-- The determinant is bounded by a constant times the `n`-th power of the entry norm. -/
private theorem exists_abs_det_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Matrix (Fin n) (Fin n) F,
      LocalField.residueNormalizedAbsoluteValue F A.det ≤ C * entryNorm F n A ^ n := by
  simpa only [Fintype.card_fin] using exists_abs_le_entryNorm_pow (n := n) Matrix.det
    continuous_id.matrix_det (Fintype.card (Fin n)) fun c A => Matrix.det_smul A c

private theorem continuous_matrixHeight' (hn : 0 < n) : Continuous (matrixHeight F n) := by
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

private theorem entryNorm_le_exp_matrixHeight (hn : 0 < n) (g : GeneralLinear n F) :
    entryNorm F n g.val ≤ Real.exp (matrixHeight F n g) := by
  rw [matrixHeight, Real.exp_log (zero_lt_one.trans_le (one_le_max_entryNorm hn g))]
  exact le_max_left _ _

private theorem entryNorm_inv_le_exp_matrixHeight (hn : 0 < n) (g : GeneralLinear n F) :
    entryNorm F n (g⁻¹ : GeneralLinear n F).val ≤ Real.exp (matrixHeight F n g) := by
  rw [matrixHeight, Real.exp_log (zero_lt_one.trans_le (one_le_max_entryNorm hn g))]
  exact le_max_right _ _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem weylDiscriminant_ne_zero {g : GeneralLinear n F}
    (hg : IsRegularSemisimple g) : weylDiscriminant g ≠ 0 := by
  have h := det_ordinaryWeylDifferential g hg
  exact h.2 ▸ h.1.ne_zero

/-- The absolute Weyl discriminant on regular semisimple points, extended by zero. -/
private def regDisc (g : GeneralLinear n F) : ℝ :=
  {g : GeneralLinear n F | IsRegularSemisimple g}.indicator
    (fun g => LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) g

private theorem regDisc_nonneg (g : GeneralLinear n F) : 0 ≤ regDisc g :=
  Set.indicator_nonneg (fun _ _ => AbsoluteValue.nonneg _ _) g

private theorem regDisc_rpow_neg_le {δ : ℝ} (hδ : 0 < δ) (g : GeneralLinear n F) :
    regDisc g ^ (-δ) ≤
      LocalField.residueNormalizedAbsoluteValue F (adjointEta F g.val) ^ (-δ) *
        LocalField.residueNormalizedAbsoluteValue F g.val.det ^ (δ * ((n - 1 : ℕ) : ℝ)) := by
  set absF := LocalField.residueNormalizedAbsoluteValue F
  by_cases hg : IsRegularSemisimple g
  · have hd : 0 < absF g.val.det := AbsoluteValue.pos _ g.det_ne_zero
    rw [regDisc, Set.indicator_of_mem (show g ∈ {g : GeneralLinear n F | IsRegularSemisimple g} from hg), adjointEta_generalLinear_eq g hg, map_mul, map_pow,
      Real.mul_rpow (AbsoluteValue.nonneg _ _) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hd.le, mul_assoc, ← Real.rpow_add hd]
    have h : ((n - 1 : ℕ) : ℝ) * -δ + δ * ((n - 1 : ℕ) : ℝ) = 0 := by ring
    rw [h, Real.rpow_zero, mul_one]
  · rw [regDisc, Set.indicator_of_notMem (show g ∉ {g : GeneralLinear n F | IsRegularSemisimple g} from hg), Real.zero_rpow (neg_ne_zero.mpr hδ.ne')]
    exact mul_nonneg (Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _)
      (Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _)

/-- The extended absolute discriminant grows at most exponentially in the height. -/
private theorem exists_regDisc_le (hn : 0 < n) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ g : GeneralLinear n F,
      regDisc g ≤ C * Real.exp (a * matrixHeight F n g) := by
  obtain ⟨Cη, hCη, hη⟩ := exists_abs_adjointEta_le (F := F) (n := n)
  obtain ⟨Cd, hCd, hdet⟩ := exists_abs_det_le (F := F) (n := n)
  set k := Module.finrank F (Matrix (Fin n) (Fin n) F) -
    lieAlgebraRank F (Matrix (Fin n) (Fin n) F)
  set absF := LocalField.residueNormalizedAbsoluteValue F
  refine ⟨Cη * Cd ^ (n - 1), ((k + n * (n - 1) : ℕ) : ℝ), by positivity, by positivity,
    fun g => ?_⟩
  by_cases hg : IsRegularSemisimple g
  · rw [regDisc, Set.indicator_of_mem (show g ∈ {g : GeneralLinear n F | IsRegularSemisimple g} from hg)]
    set E := Real.exp (matrixHeight F n g)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hd1 : absF g.val.det * absF (g⁻¹ : GeneralLinear n F).val.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.det_one, map_one]
    have hD : absF (weylDiscriminant g) =
        absF (adjointEta F g.val) * absF (g⁻¹ : GeneralLinear n F).val.det ^ (n - 1) := by
      rw [adjointEta_generalLinear_eq g hg, map_mul, map_pow, mul_assoc, ← mul_pow, hd1,
        one_pow, mul_one]
    have h1 : absF (adjointEta F g.val) ≤ Cη * E ^ k :=
      (hη _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (entryNorm_nonneg _)
        (entryNorm_le_exp_matrixHeight hn g) k) hCη)
    have h2 : absF (g⁻¹ : GeneralLinear n F).val.det ≤ Cd * E ^ n :=
      (hdet _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (entryNorm_nonneg _)
        (entryNorm_inv_le_exp_matrixHeight hn g) n) hCd)
    rw [hD, Real.exp_nat_mul]
    calc absF (adjointEta F g.val) * absF (g⁻¹ : GeneralLinear n F).val.det ^ (n - 1)
        ≤ (Cη * E ^ k) * (Cd * E ^ n) ^ (n - 1) :=
          mul_le_mul h1 (pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) h2 _)
            (pow_nonneg (AbsoluteValue.nonneg _ _) _) (by positivity)
      _ = Cη * Cd ^ (n - 1) * E ^ (k + n * (n - 1)) := by
          rw [mul_pow, ← pow_mul, pow_add]; ring
  · rw [regDisc, Set.indicator_of_notMem (show g ∉ {g : GeneralLinear n F | IsRegularSemisimple g} from hg)]
    positivity


/-! ### Additive Haar measure on the torus Lie algebra -/

section LieMeasure

variable (γ : GeneralLinear n F)

private theorem isModuleTopology_weylTorusLie : IsModuleTopology F (weylTorusLie γ) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : CompleteSpace F := LocalGalois.localNormedField_complete F
  exact isModuleTopologyOfFiniteDimensional

attribute [local instance] isModuleTopology_weylTorusLie

private theorem isClosed_weylTorusLie :
    IsClosed (weylTorusLie γ : Set (Matrix (Fin n) (Fin n) F)) := by
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have hc : Continuous (adjointDefect γ) := IsModuleTopology.continuous_of_linearMap _
  have h : (weylTorusLie γ : Set (Matrix (Fin n) (Fin n) F)) = adjointDefect γ ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage, Set.mem_singleton_iff]
  rw [h]
  exact isClosed_singleton.preimage hc

/-- Closed entry-norm balls in the torus Lie algebra. -/
private def lieBall (ρ : ℝ) : Set (weylTorusLie γ) := {x | entryNorm F n x.val ≤ ρ}

private theorem isCompact_lieBall (ρ : ℝ) : IsCompact (lieBall γ ρ) :=
  (isClosed_weylTorusLie γ).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_entryNorm_le ρ)

private theorem measurableSet_lieBall [MeasurableSpace (weylTorusLie γ)]
    [BorelSpace (weylTorusLie γ)] (ρ : ℝ) : MeasurableSet (lieBall γ ρ) :=
  (isCompact_lieBall γ ρ).isClosed.measurableSet

private theorem measure_lieBall_pos [MeasurableSpace (weylTorusLie γ)]
    [BorelSpace (weylTorusLie γ)] (ξ : Measure (weylTorusLie γ)) [ξ.IsAddHaarMeasure] :
    0 < ξ (lieBall γ 1) := by
  let S : Set (weylTorusLie γ) :=
    ⋂ (i : Fin n) (j : Fin n), {x | LocalField.residueNormalizedAbsoluteValue F (x.val i j) < 1}
  have hS : IsOpen S := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)))
      continuous_const
  have h0 : (0 : weylTorusLie γ) ∈ S := by
    simp only [S, mem_iInter, mem_ofPred_eq, Submodule.coe_zero, Matrix.zero_apply, map_zero,
      zero_lt_one, implies_true]
  have hsub : S ⊆ lieBall γ 1 := fun x hx => by
    simp only [S, mem_iInter, mem_ofPred_eq] at hx
    exact entryNorm_le zero_le_one fun i j => (hx i j).le
  exact (hS.measure_pos ξ ⟨0, h0⟩).trans_le (measure_mono hsub)

private theorem measure_lieBall_lt_top [MeasurableSpace (weylTorusLie γ)]
    [BorelSpace (weylTorusLie γ)] (ξ : Measure (weylTorusLie γ)) [ξ.IsAddHaarMeasure] (ρ : ℝ) :
    ξ (lieBall γ ρ) < ∞ :=
  (isCompact_lieBall γ ρ).measure_lt_top

/-- Change of variables along a linear automorphism of the torus Lie algebra. -/
private theorem lintegral_comp_linearEquiv [MeasurableSpace (weylTorusLie γ)]
    [BorelSpace (weylTorusLie γ)] (ξ : Measure (weylTorusLie γ)) [ξ.IsAddHaarMeasure]
    (S : weylTorusLie γ ≃ₗ[F] weylTorusLie γ) {g : weylTorusLie γ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (S x) ∂ξ =
      (((distribHaarChar F (LinearEquiv.det S))⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, g x ∂ξ := by
  have hS : Measurable S := (IsModuleTopology.continuous_of_linearMap S.toLinearMap).measurable
  rw [← lintegral_map hg hS, Langlands.HarmonicAnalysis.map_linearEquiv_addHaar,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

private theorem measure_preimage_linearEquiv [MeasurableSpace (weylTorusLie γ)]
    [BorelSpace (weylTorusLie γ)] (ξ : Measure (weylTorusLie γ)) [ξ.IsAddHaarMeasure]
    (S : weylTorusLie γ ≃ₗ[F] weylTorusLie γ) {s : Set (weylTorusLie γ)} (hs : MeasurableSet s) :
    ξ (S ⁻¹' s) = (((distribHaarChar F (LinearEquiv.det S))⁻¹ : ℝ≥0) : ℝ≥0∞) * ξ s := by
  have h := lintegral_comp_linearEquiv γ ξ S (measurable_one.indicator hs)
  simp only [lintegral_indicator_one hs] at h
  have hSm : Measurable (S : weylTorusLie γ → weylTorusLie γ) :=
    (IsModuleTopology.continuous_of_linearMap S.toLinearMap).measurable
  rw [← h, ← lintegral_indicator_one (hs.preimage hSm)]
  rfl

private theorem coe_distribHaarChar_inv (c : Fˣ) :
    (((distribHaarChar F c)⁻¹ : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F (c : F))⁻¹ := by
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv,
    HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem det_smulOfUnit (c : Fˣ) :
    LinearEquiv.det (LinearEquiv.smulOfUnit c : weylTorusLie γ ≃ₗ[F] weylTorusLie γ) =
      c ^ Module.finrank F (weylTorusLie γ) := by
  ext
  rw [LinearEquiv.coe_det, Units.val_pow_eq_pow_val]
  have h : ((LinearEquiv.smulOfUnit c : weylTorusLie γ ≃ₗ[F] weylTorusLie γ) :
      weylTorusLie γ →ₗ[F] weylTorusLie γ) = (c : F) • LinearMap.id := by
    ext x
    rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]

private theorem entryNorm_le_of_smul (c : F) (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) F) :
    LocalField.residueNormalizedAbsoluteValue F c * entryNorm F n A ≤ entryNorm F n (c • A) := by
  have hpos : 0 < LocalField.residueNormalizedAbsoluteValue F c := AbsoluteValue.pos _ hc
  have h := entryNorm_smul_le c⁻¹ (c • A)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, map_inv₀] at h
  calc LocalField.residueNormalizedAbsoluteValue F c * entryNorm F n A
      ≤ LocalField.residueNormalizedAbsoluteValue F c *
          ((LocalField.residueNormalizedAbsoluteValue F c)⁻¹ * entryNorm F n (c • A)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = entryNorm F n (c • A) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Haar measure of a ball of radius `|ϖ|⁻ᵐ` against the unit ball. -/
private theorem measure_lieBall_zpow_le [MeasurableSpace (weylTorusLie γ)]
    [BorelSpace (weylTorusLie γ)] (ξ : Measure (weylTorusLie γ)) [ξ.IsAddHaarMeasure]
    {ϖ : F} (hϖ : ϖ ≠ 0) (m : ℕ) :
    ξ (lieBall γ ((LocalField.residueNormalizedAbsoluteValue F ϖ)⁻¹ ^ m)) ≤
      ENNReal.ofReal ((LocalField.residueNormalizedAbsoluteValue F ϖ)⁻¹ ^
        (m * Module.finrank F (weylTorusLie γ))) * ξ (lieBall γ 1) := by
  set a := LocalField.residueNormalizedAbsoluteValue F ϖ
  have ha : 0 < a := AbsoluteValue.pos _ hϖ
  let c : Fˣ := Units.mk0 ϖ hϖ ^ m
  have hc : LocalField.residueNormalizedAbsoluteValue F (c : F) = a ^ m := by
    simp [c, a]
  let S : weylTorusLie γ ≃ₗ[F] weylTorusLie γ := LinearEquiv.smulOfUnit c
  have hsub : lieBall γ (a⁻¹ ^ m) ⊆ S ⁻¹' lieBall γ 1 := fun x hx => by
    change entryNorm F n ((c : F) • x.val) ≤ 1
    refine (entryNorm_smul_le _ _).trans ?_
    rw [hc]
    calc a ^ m * entryNorm F n x.val ≤ a ^ m * a⁻¹ ^ m :=
          mul_le_mul_of_nonneg_left hx (pow_nonneg ha.le m)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [measure_preimage_linearEquiv γ ξ S (measurableSet_lieBall γ 1), det_smulOfUnit,
    coe_distribHaarChar_inv, Units.val_pow_eq_pow_val, map_pow, hc, ← pow_mul, inv_pow]

/-- A lower entry-norm bound for a linear automorphism bounds its Haar modulus. -/
private theorem coe_distribHaarChar_det_inv_le [MeasurableSpace (weylTorusLie γ)]
    [BorelSpace (weylTorusLie γ)] (ξ : Measure (weylTorusLie γ)) [ξ.IsAddHaarMeasure]
    {ϖ : F} (hϖ : ϖ ≠ 0) (m : ℕ) (S : weylTorusLie γ ≃ₗ[F] weylTorusLie γ)
    (hS : ∀ x : weylTorusLie γ, entryNorm F n x.val ≤
      (LocalField.residueNormalizedAbsoluteValue F ϖ)⁻¹ ^ m * entryNorm F n (S x).val) :
    (((distribHaarChar F (LinearEquiv.det S))⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      ENNReal.ofReal ((LocalField.residueNormalizedAbsoluteValue F ϖ)⁻¹ ^
        (m * Module.finrank F (weylTorusLie γ))) := by
  set a := LocalField.residueNormalizedAbsoluteValue F ϖ
  have hsub : S ⁻¹' lieBall γ 1 ⊆ lieBall γ (a⁻¹ ^ m) := fun x hx => by
    refine (hS x).trans ?_
    have hx' : entryNorm F n (S x).val ≤ 1 := hx
    calc a⁻¹ ^ m * entryNorm F n (S x).val ≤ a⁻¹ ^ m * 1 :=
          mul_le_mul_of_nonneg_left hx' (pow_nonneg (inv_nonneg.mpr (AbsoluteValue.nonneg _ _)) m)
      _ = a⁻¹ ^ m := mul_one _
  have h := (measure_mono hsub).trans (measure_lieBall_zpow_le γ ξ hϖ m)
  rw [measure_preimage_linearEquiv γ ξ S (measurableSet_lieBall γ 1)] at h
  exact (ENNReal.mul_le_mul_iff_left (measure_lieBall_pos γ ξ).ne'
    (measure_lieBall_lt_top γ ξ 1).ne).mp h

section Adjoint

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A small negative power of the adjoint coefficient is integrable on the unit ball
of the torus Lie algebra of a regular semisimple element. -/
private theorem exists_lintegral_lieBall_adjointEta_lt_top (hγ : IsRegularSemisimple γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ [MeasurableSpace (weylTorusLie γ)] [BorelSpace (weylTorusLie γ)]
      (ξ : Measure (weylTorusLie γ)) [ξ.IsAddHaarMeasure],
      ∫⁻ y in lieBall γ 1, ENNReal.ofReal
        (LocalField.residueNormalizedAbsoluteValue F (adjointEta F y.val) ^ (-δ)) ∂ξ < ∞ := by
  classical
  obtain ⟨r, hr, habs⟩ := exists_abs_eq_norm_rpow F
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let b := Module.finBasis F (weylTorusLie γ)
  let e := b.equivFun.toContinuousLinearEquiv
  let Lm := (LieAlgebra.ad F (Matrix (Fin n) (Fin n) F)).toLinearMap.comp
    (weylTorusLie γ).subtype
  let rk := lieAlgebraRank F (Matrix (Fin n) (Fin n) F)
  let d := Module.finrank F (Matrix (Fin n) (Fin n) F) - rk
  let P := (LinearMap.polyCharpoly Lm b).coeff rk
  have hEta (y : weylTorusLie γ) : adjointEta F y.val = MvPolynomial.eval (e y) P := by
    change adjointEta F (y : Matrix (Fin n) (Fin n) F) = MvPolynomial.eval (b.repr y) P
    have h := LinearMap.polyCharpoly_coeff_eval Lm b y rk
    simpa only [P, rk, adjointEta, Lm, LinearMap.comp_apply, Submodule.subtype_apply,
      LieHom.coe_toLinearMap, adjointEndomorphism_eq_ad] using h.symm
  have hγL : γ.val ∈ weylTorusLie γ := (mem_ker_adjointDefect_iff γ _).mpr (Commute.refl _)
  have hp : P ≠ 0 := fun h => by
    have h' := hEta ⟨γ.val, hγL⟩
    rw [h, map_zero, adjointEta_generalLinear_eq γ hγ] at h'
    exact mul_ne_zero (weylDiscriminant_ne_zero hγ) (pow_ne_zero _ γ.det_ne_zero) h'
  have hr' : rk ≤ Module.finrank F (Matrix (Fin n) (Fin n) F) := by
    have h := (lieAlgebraRank_le F (γ.val : Matrix (Fin n) (Fin n) F)).trans
      (Polynomial.natTrailingDegree_le_natDegree _)
    rwa [LinearMap.charpoly_natDegree] at h
  have hhom : P.IsHomogeneous d :=
    LinearMap.polyCharpoly_coeff_isHomogeneous Lm b rk d (Nat.add_sub_of_le hr')
  obtain ⟨δ, hδ, hi⟩ := Langlands.Analysis.homogeneousPolynomialNegativePower P d hhom hp
  refine ⟨δ / r, div_pos hδ hr, ?_⟩
  intro _ _ ξ _
  let ν := ξ.map e
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map ξ
  have hpres : MeasurePreserving e ξ ν := ⟨e.continuous.measurable, rfl⟩
  have hK := isCompact_lieBall γ 1
  have h := (hi ν).integrableOn_isCompact (hK.image e.continuous)
  have h' := (hpres.integrableOn_image e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).1 h
  change IntegrableOn (fun y : weylTorusLie γ => ‖MvPolynomial.eval (e y) P‖ ^ (-δ))
    (lieBall γ 1) ξ at h'
  have heq : (fun y : weylTorusLie γ => ‖MvPolynomial.eval (e y) P‖ ^ (-δ)) =
      fun y => LocalField.residueNormalizedAbsoluteValue F (adjointEta F y.val) ^ (-(δ / r)) := by
    funext y
    rw [hEta, habs, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp
  rw [heq] at h'
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y =>
    Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _)).mp h'.2

end Adjoint

/-- Left multiplication by a unit of the centralizer, as a linear automorphism of the torus
Lie algebra. -/
private def lieMulLeft (P Q : Matrix (Fin n) (Fin n) F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : Commute P γ.val) (hQ : Commute Q γ.val) : weylTorusLie γ ≃ₗ[F] weylTorusLie γ where
  toFun x := ⟨P * x.val, (mem_ker_adjointDefect_iff γ _).mpr
    (hP.mul_left ((mem_ker_adjointDefect_iff γ _).mp x.property))⟩
  invFun x := ⟨Q * x.val, (mem_ker_adjointDefect_iff γ _).mpr
    (hQ.mul_left ((mem_ker_adjointDefect_iff γ _).mp x.property))⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' c x := Subtype.ext (Matrix.mul_smul _ _ _)
  left_inv x := Subtype.ext (by
    change Q * (P * x.val) = x.val
    rw [← mul_assoc, hQP, one_mul])
  right_inv x := Subtype.ext (by
    change P * (Q * x.val) = x.val
    rw [← mul_assoc, hPQ, one_mul])

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem lieMulLeft_val (P Q : Matrix (Fin n) (Fin n) F) (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (hP : Commute P γ.val) (hQ : Commute Q γ.val) (x : weylTorusLie γ) :
    (lieMulLeft γ P Q hPQ hQP hP hQ x).val = P * x.val := rfl

private theorem entryNorm_add_le (A B : Matrix (Fin n) (Fin n) F) :
    entryNorm F n (A + B) ≤ entryNorm F n A + entryNorm F n B :=
  entryNorm_le (add_nonneg (entryNorm_nonneg A) (entryNorm_nonneg B)) fun i j => by
    rw [Matrix.add_apply]
    exact (AbsoluteValue.add_le _ _ _).trans (add_le_add (le_entryNorm A i j) (le_entryNorm B i j))

private theorem measurable_adjointEta_rpow [MeasurableSpace (weylTorusLie γ)]
    [BorelSpace (weylTorusLie γ)] (δ : ℝ) :
    Measurable fun y : weylTorusLie γ => ENNReal.ofReal
      (LocalField.residueNormalizedAbsoluteValue F (adjointEta F y.val) ^ (-δ)) := by
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have hc : Continuous fun y : weylTorusLie γ =>
      LocalField.residueNormalizedAbsoluteValue F (adjointEta F y.val) :=
    (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      ((continuous_adjointEta F _).comp continuous_subtype_val)
  exact ENNReal.measurable_ofReal.comp (hc.measurable.pow_const _)

/-- Negative powers of the adjoint coefficient on a torus translate of a ball are controlled
by their integral over the unit ball, with a factor exponential in the height. -/
private theorem exists_lintegral_lieBall_mul_le (hn : 0 < n) [MeasurableSpace (weylTorusLie γ)]
    [BorelSpace (weylTorusLie γ)] (ξ : Measure (weylTorusLie γ)) [ξ.IsAddHaarMeasure]
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ τ : GeneralLinear n F, Commute τ.val γ.val →
      ∫⁻ x in lieBall γ R, ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F
          (adjointEta F (τ.val * (1 + x.val))) ^ (-δ)) ∂ξ ≤
        ENNReal.ofReal (C * Real.exp (c * matrixHeight F n τ)) *
          ∫⁻ x in lieBall γ 1, ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F
            (adjointEta F x.val) ^ (-δ)) ∂ξ := by
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := exists_abs_pos_lt_one F
  set absF := LocalField.residueNormalizedAbsoluteValue F
  set a := absF ϖ
  have hϖ : ϖ ≠ 0 := fun h => by simp [a, absF, h] at hϖ0
  have ha1 : 1 < a⁻¹ := (one_lt_inv₀ hϖ0).mpr hϖ1
  set k := Module.finrank F (weylTorusLie γ)
  set R' := 1 + max R 0
  have hR' : 1 ≤ R' := le_add_of_nonneg_right (le_max_right _ _)
  refine ⟨(a⁻¹ * R') ^ (2 * k), 2 * k, by positivity, by positivity, fun τ hτ => ?_⟩
  set E := Real.exp (matrixHeight F n τ)
  have hE1 : 1 ≤ E := Real.one_le_exp (matrixHeight_nonneg τ)
  have hEτ : entryNorm F n τ.val ≤ E := entryNorm_le_exp_matrixHeight hn τ
  have hEτi : entryNorm F n (τ⁻¹ : GeneralLinear n F).val ≤ E :=
    entryNorm_inv_le_exp_matrixHeight hn τ
  obtain ⟨m₀, hm₀, hm₀'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hR' hE1) ha1
  set m := m₀ + 1
  have hm1 : R' * E < a⁻¹ ^ m := hm₀'
  have hm2 : a⁻¹ ^ m ≤ a⁻¹ * (R' * E) := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hm₀ (by positivity)
  let c : Fˣ := Units.mk0 ϖ hϖ ^ m
  have hc : absF (c : F) = a ^ m := by simp [c, a, absF]
  have hci : absF ((c⁻¹ : Fˣ) : F) = a⁻¹ ^ m := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hc, inv_pow]
  let P : Matrix (Fin n) (Fin n) F := (c : F) • τ.val
  let Q : Matrix (Fin n) (Fin n) F := ((c⁻¹ : Fˣ) : F) • (τ⁻¹ : GeneralLinear n F).val
  have hPQ : P * Q = 1 := by
    simp only [P, Q, smul_mul_smul_comm, Units.mul_inv, τ.mul_inv, one_smul]
  have hQP : Q * P = 1 := by
    simp only [P, Q, smul_mul_smul_comm, Units.inv_mul, τ.inv_mul, one_smul]
  have hP : Commute P γ.val := hτ.smul_left _
  have hQ : Commute Q γ.val := (hτ.units_inv_left).smul_left _
  let S := lieMulLeft γ P Q hPQ hQP hP hQ
  let oneL : weylTorusLie γ := ⟨1, (mem_ker_adjointDefect_iff γ _).mpr (Commute.one_left _)⟩
  let h : weylTorusLie γ → ℝ≥0∞ := fun y => ENNReal.ofReal (absF (adjointEta F y.val) ^ (-δ))
  have hh : Measurable h := measurable_adjointEta_rpow γ δ
  let g := (lieBall γ 1).indicator h
  have hg : Measurable g := hh.indicator (measurableSet_lieBall γ 1)
  have hSx (x : weylTorusLie γ) :
      τ.val * (1 + x.val) = ((c⁻¹ : Fˣ) : F) • (S (oneL + x)).val := by
    rw [lieMulLeft_val, Submodule.coe_add]
    change τ.val * (1 + x.val) = ((c⁻¹ : Fˣ) : F) • (((c : F) • τ.val) * (1 + x.val))
    rw [Matrix.smul_mul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hball (x : weylTorusLie γ) (hx : x ∈ lieBall γ R) : S (oneL + x) ∈ lieBall γ 1 := by
    change entryNorm F n ((c : F) • τ.val * (1 + x.val)) ≤ 1
    have h1 : entryNorm F n (1 + x.val) ≤ R' := by
      refine (entryNorm_add_le _ _).trans ?_
      rw [entryNorm_one hn]
      exact add_le_add le_rfl ((show entryNorm F n x.val ≤ R from hx).trans (le_max_left _ _))
    rw [Matrix.smul_mul]
    refine (entryNorm_smul_le _ _).trans ?_
    rw [hc]
    have h2 : entryNorm F n (τ.val * (1 + x.val)) ≤ E * R' :=
      (entryNorm_mul_le _ _).trans (mul_le_mul hEτ h1 (entryNorm_nonneg _) (by positivity))
    have hpos : 0 < a ^ m := pow_pos hϖ0 m
    calc a ^ m * entryNorm F n (τ.val * (1 + x.val)) ≤ a ^ m * (R' * E) := by
          rw [mul_comm R' E]; exact mul_le_mul_of_nonneg_left h2 hpos.le
      _ ≤ a ^ m * a⁻¹ ^ m := mul_le_mul_of_nonneg_left hm1.le hpos.le
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hϖ0.ne', one_pow]
  have hpt (x : weylTorusLie γ) (hx : x ∈ lieBall γ R) :
      ENNReal.ofReal (absF (adjointEta F (τ.val * (1 + x.val))) ^ (-δ)) ≤ g (S (oneL + x)) := by
    change _ ≤ (lieBall γ 1).indicator h (S (oneL + x))
    rw [Set.indicator_of_mem (hball x hx), hSx, adjointEta_smul, map_mul, map_pow, hci]
    apply ENNReal.ofReal_le_ofReal
    set z := absF (adjointEta F (S (oneL + x)).val)
    have hz : 0 ≤ z := AbsoluteValue.nonneg _ _
    have hq : 1 ≤ (a⁻¹ ^ m) ^ (Module.finrank F (Matrix (Fin n) (Fin n) F) -
        lieAlgebraRank F (Matrix (Fin n) (Fin n) F)) := one_le_pow₀ (one_le_pow₀ ha1.le)
    rcases hz.eq_or_lt with hz0 | hz0
    · rw [← hz0, mul_zero]
    · rw [Real.mul_rpow (by positivity) hz]
      refine mul_le_of_le_one_left (Real.rpow_nonneg hz _) ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hδ.le)
  have hmod : (((distribHaarChar F (LinearEquiv.det S))⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      ENNReal.ofReal (a⁻¹ ^ (2 * m * k)) := by
    refine coe_distribHaarChar_det_inv_le γ ξ hϖ (2 * m) S fun x => ?_
    have hx : x.val = Q * (S x).val := by
      rw [lieMulLeft_val, ← mul_assoc, hQP, one_mul]
    have hQn : entryNorm F n Q ≤ a⁻¹ ^ m * E := by
      refine (entryNorm_smul_le _ _).trans ?_
      rw [hci]
      exact mul_le_mul_of_nonneg_left hEτi (by positivity)
    have hEm : E ≤ a⁻¹ ^ m := (le_mul_of_one_le_left (by positivity) hR').trans hm1.le
    rw [hx]
    refine (entryNorm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (entryNorm_nonneg _)
    calc entryNorm F n Q ≤ a⁻¹ ^ m * E := hQn
      _ ≤ a⁻¹ ^ m * a⁻¹ ^ m := mul_le_mul_of_nonneg_left hEm (by positivity)
      _ = a⁻¹ ^ (2 * m) := by rw [← pow_add, two_mul]
  calc ∫⁻ x in lieBall γ R, ENNReal.ofReal (absF (adjointEta F (τ.val * (1 + x.val))) ^ (-δ)) ∂ξ
      ≤ ∫⁻ x in lieBall γ R, g (S (oneL + x)) ∂ξ :=
        setLIntegral_mono' (measurableSet_lieBall γ R) hpt
    _ ≤ ∫⁻ x, g (S (oneL + x)) ∂ξ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, g (S x) ∂ξ := lintegral_add_left_eq_self (fun y => g (S y)) oneL
    _ = (((distribHaarChar F (LinearEquiv.det S))⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, g x ∂ξ :=
        lintegral_comp_linearEquiv γ ξ S hg
    _ = (((distribHaarChar F (LinearEquiv.det S))⁻¹ : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ x in lieBall γ 1, h x ∂ξ := by
        rw [lintegral_indicator (measurableSet_lieBall γ 1)]
    _ ≤ ENNReal.ofReal ((a⁻¹ * R') ^ (2 * k) * Real.exp (2 * k * matrixHeight F n τ)) *
          ∫⁻ x in lieBall γ 1, h x ∂ξ := by
        gcongr
        refine hmod.trans (ENNReal.ofReal_le_ofReal ?_)
        have hE : Real.exp (2 * k * matrixHeight F n τ) = E ^ (2 * k) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
        rw [hE, ← mul_pow, show 2 * m * k = m * (2 * k) by ring, pow_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc a⁻¹ ^ m ≤ a⁻¹ * (R' * E) := hm2
          _ = a⁻¹ * R' * E := by ring

end LieMeasure

private theorem entryNorm_sub_le (A B : Matrix (Fin n) (Fin n) F) :
    entryNorm F n (A - B) ≤ entryNorm F n A + entryNorm F n B :=
  entryNorm_le (add_nonneg (entryNorm_nonneg A) (entryNorm_nonneg B)) fun i j => by
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (AbsoluteValue.add_le _ _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    exact add_le_add (le_entryNorm A i j) (le_entryNorm B i j)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem torus_mul_comm (T : WeylTorus F n) (a b : T.val) : a * b = b * a := by
  obtain ⟨γ, hγ, hT⟩ := T.property
  have ha : a.val ∈ glCentralizer γ := by rw [hT]; exact a.property
  have hb : b.val ∈ glCentralizer γ := by rw [hT]; exact b.property
  have h := congrArg Subtype.val (glCentralizer_mul_comm hγ ⟨a.val, ha⟩ ⟨b.val, hb⟩)
  exact Subtype.ext h

/-- Logarithmic moments are bounded by a polynomial factor and a damped negative power. -/
private theorem exists_one_add_abs_log_pow_le {A c δ : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hδ : 0 < δ) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L Φ : ℝ, 1 ≤ L → 0 ≤ Φ → Φ ≤ Real.exp (A * L) →
      (1 + |Real.log Φ|) ^ N ≤ K * L ^ N * (1 + Real.exp (-(c * (L - 1))) * Φ ^ (-δ)) := by
  set β := 1 + (c + 1) / δ
  have hβ : 1 ≤ β := le_add_of_nonneg_right (by positivity)
  have hfac : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  refine ⟨(1 + A) ^ N + β ^ N * N.factorial + 1, by positivity, fun L Φ hL hΦ hΦA => ?_⟩
  set K := (1 + A) ^ N + β ^ N * N.factorial + 1
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hLN : 1 ≤ L ^ N := one_le_pow₀ hL
  have hA' : 0 ≤ (1 + A) ^ N := by positivity
  have hB' : 0 ≤ β ^ N * (N.factorial : ℝ) := by positivity
  have hextra : 0 ≤ Real.exp (-(c * (L - 1))) * Φ ^ (-δ) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hΦ _)
  have hbase : K * L ^ N ≤ K * L ^ N * (1 + Real.exp (-(c * (L - 1))) * Φ ^ (-δ)) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hextra)
  rcases hΦ.eq_or_lt with h0 | hpos
  · have hlog : Real.log Φ = 0 := by rw [← h0, Real.log_zero]
    rw [hlog, abs_zero, add_zero, one_pow]
    refine le_trans ?_ hbase
    calc (1 : ℝ) ≤ K := by linarith
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * L ^ N := mul_le_mul_of_nonneg_left hLN (by positivity)
  rcases le_or_gt 1 Φ with h1 | h1
  · have hlog0 : 0 ≤ Real.log Φ := Real.log_nonneg h1
    have hlog : Real.log Φ ≤ A * L := by
      rw [Real.log_le_iff_le_exp hpos]; exact hΦA
    rw [abs_of_nonneg hlog0]
    refine le_trans ?_ hbase
    calc (1 + Real.log Φ) ^ N ≤ ((1 + A) * L) ^ N := by
          apply pow_le_pow_left₀ (by positivity)
          nlinarith
      _ = (1 + A) ^ N * L ^ N := mul_pow _ _ _
      _ ≤ K * L ^ N := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hlogneg : Real.log Φ < 0 := Real.log_neg hpos h1
    set x := -Real.log Φ with hxdef
    have hx : 0 < x := neg_pos.mpr hlogneg
    have habs : |Real.log Φ| = x := abs_of_neg hlogneg
    have hΦδ : Φ ^ (-δ) = Real.exp (δ * x) := by
      rw [Real.rpow_def_of_pos hpos, hxdef]; congr 1; ring
    rw [habs]
    set y := x / L with hydef
    have hy : 0 ≤ y := div_nonneg hx.le hL0
    have hxy : x = L * y := by rw [hydef]; field_simp
    have h1x : 1 + x ≤ L * (1 + y) := by rw [mul_add, mul_one, ← hxy]; linarith
    have hpow : (1 + x) ^ N ≤ L ^ N * (1 + y) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1x _
    rcases le_or_gt y ((c + 1) / δ) with hy1 | hy1
    · refine hpow.trans (le_trans ?_ hbase)
      rw [mul_comm K]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + y) ^ N ≤ β ^ N := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ β ^ N * N.factorial := le_mul_of_one_le_right (by positivity) hfac
        _ ≤ K := by linarith
    · set w := δ * y - c with hwdef
      have hw : 1 < w := by
        have := (div_lt_iff₀ hδ).mp hy1
        rw [hwdef]; linarith
      have hδβ : δ * β = δ + c + 1 := by
        simp only [β]; field_simp; ring
      have hyw : 1 + y ≤ β * w := by
        have h : δ * (1 + y) ≤ δ * (β * w) := by
          rw [← mul_assoc, hδβ, hwdef]
          nlinarith
        exact le_of_mul_le_mul_left h hδ
      have hwN : w ^ N ≤ Real.exp w * N.factorial :=
        (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp w (by linarith) N)
      have hexp : Real.exp w ≤ Real.exp (-(c * (L - 1))) * Φ ^ (-δ) := by
        rw [hΦδ, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hLw : w ≤ L * w := le_mul_of_one_le_left (by linarith) hL
        have : L * w = δ * x - c * L := by rw [hwdef, hxy]; ring
        nlinarith
      calc (1 + x) ^ N ≤ L ^ N * (1 + y) ^ N := hpow
        _ ≤ L ^ N * (β ^ N * (Real.exp w * N.factorial)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (1 + y) ^ N ≤ (β * w) ^ N := pow_le_pow_left₀ (by positivity) hyw _
              _ = β ^ N * w ^ N := mul_pow _ _ _
              _ ≤ β ^ N * (Real.exp w * N.factorial) :=
                  mul_le_mul_of_nonneg_left hwN (by positivity)
        _ = L ^ N * (β ^ N * N.factorial) * Real.exp w := by ring
        _ ≤ K * L ^ N * (Real.exp (-(c * (L - 1))) * Φ ^ (-δ)) := by
            rw [mul_comm K]
            refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hexp
              (Real.exp_pos _).le (by positivity)
        _ ≤ K * L ^ N * (1 + Real.exp (-(c * (L - 1))) * Φ ^ (-δ)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

section Group

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

private theorem measurable_regDisc : Measurable (regDisc (F := F) (n := n)) :=
  ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
    continuous_weylDiscriminant).measurable.indicator
    (regularSemisimpleOpenConull F n).1.measurableSet

/-- Averages over a compact open subgroup of a small negative power of the discriminant grow
at most exponentially in the height of the translate. -/
private theorem exists_setLIntegral_regDisc_rpow_neg_le (hn : 0 < n) (T : WeylTorus F n)
    (μ : Measure T.val) [μ.IsHaarMeasure] (U : OpenSubgroup T.val)
    (hU : IsCompact (U : Set T.val)) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ c ∧ ∀ τ : T.val,
      ∫⁻ u in (U : Set T.val), ENNReal.ofReal (regDisc (τ * u).val ^ (-δ)) ∂μ ≤
        ENNReal.ofReal (C * Real.exp (c * matrixHeight F n τ.val)) := by
  obtain ⟨γ, hγ, hT⟩ := T.property
  set absF := LocalField.residueNormalizedAbsoluteValue F
  have : IsModuleTopology F (weylTorusLie γ) := isModuleTopology_weylTorusLie γ
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have : T2Space F := LocalFieldTopology.t2Space F
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  have : LocallyCompactSpace (weylTorusLie γ) :=
    (isClosed_weylTorusLie γ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : MeasurableSpace (weylTorusLie γ) := borel _
  have : BorelSpace (weylTorusLie γ) := ⟨rfl⟩
  let ξ : Measure (weylTorusLie γ) := Measure.addHaar
  have : ξ.IsAddHaarMeasure :=
    inferInstanceAs (Measure.addHaar : Measure (weylTorusLie γ)).IsAddHaarMeasure
  obtain ⟨δ, hδ, hI⟩ := exists_lintegral_lieBall_adjointEta_lt_top γ hγ
  have hI₁ := hI ξ
  set I₁ := ∫⁻ y in lieBall γ 1, ENNReal.ofReal (absF (adjointEta F y.val) ^ (-δ)) ∂ξ
  obtain ⟨c₀, -, hmap⟩ := T.exists_affineCoordinate_haar hT U hU μ ξ
  have hσc : Continuous fun u : T.val => matrixHeight F n u.val :=
    (continuous_matrixHeight' hn).comp continuous_subtype_val
  obtain ⟨B, hB⟩ := hU.bddAbove_image hσc.continuousOn
  have hBu (u : T.val) (hu : u ∈ (U : Set T.val)) : matrixHeight F n u.val ≤ B := hB ⟨u, hu, rfl⟩
  set R := Real.exp B + 1
  have haff (u : T.val) (hu : u ∈ (U : Set T.val)) :
      T.affineCoordinate hT u ∈ lieBall γ R := by
    change entryNorm F n (u.val.val - 1) ≤ R
    refine (entryNorm_sub_le _ _).trans ?_
    rw [entryNorm_one hn]
    exact add_le_add ((entryNorm_le_exp_matrixHeight hn u.val).trans
      (Real.exp_le_exp.mpr (hBu u hu))) le_rfl
  obtain ⟨C, c, hC, hc, htr⟩ := exists_lintegral_lieBall_mul_le γ hn ξ hδ R
  obtain ⟨Cd, hCd, hdet⟩ := exists_abs_det_le (F := F) (n := n)
  set β := δ * ((n - 1 : ℕ) : ℝ)
  have hβ : 0 ≤ β := by positivity
  refine ⟨δ, Cd ^ β * Real.exp (n * β * B) * c₀ * C * I₁.toReal, n * β + c, hδ, by positivity,
    by positivity, fun τ => ?_⟩
  set σ := matrixHeight F n τ.val
  set Dτ := Cd ^ β * Real.exp (n * β * (σ + B))
  let f : weylTorusLie γ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (absF (adjointEta F (τ.val.val * (1 + x.val))) ^ (-δ))
  have hf : Measurable f := by
    have hc : Continuous fun x : weylTorusLie γ =>
        absF (adjointEta F (τ.val.val * (1 + x.val))) :=
      (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
        ((continuous_adjointEta F _).comp
          (continuous_const.mul (continuous_const.add continuous_subtype_val)))
    exact ENNReal.measurable_ofReal.comp (hc.measurable.pow_const _)
  have hpt (u : T.val) (hu : u ∈ (U : Set T.val)) :
      ENNReal.ofReal (regDisc (τ * u).val ^ (-δ)) ≤
        ENNReal.ofReal Dτ * f (T.affineCoordinate hT u) := by
    have hval : (τ * u).val.val = τ.val.val * (1 + (T.affineCoordinate hT u).val) := by
      change τ.val.val * u.val.val = τ.val.val * (1 + (u.val.val - 1))
      rw [add_sub_cancel]
    have hσu : matrixHeight F n (τ * u).val ≤ σ + B :=
      (matrixHeight_mul_le _ _).trans (add_le_add le_rfl (hBu u hu))
    have hd : absF (τ * u).val.val.det ≤ Cd * Real.exp (σ + B) ^ n :=
      (hdet _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (entryNorm_nonneg _)
        ((entryNorm_le_exp_matrixHeight hn _).trans (Real.exp_le_exp.mpr hσu)) n) hCd)
    have hdβ : absF (τ * u).val.val.det ^ β ≤ Dτ := by
      refine (Real.rpow_le_rpow (AbsoluteValue.nonneg _ _) hd hβ).trans_eq ?_
      rw [Real.mul_rpow hCd (by positivity), ← Real.exp_nat_mul, ← Real.exp_mul]
      congr 2
      ring
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (regDisc_rpow_neg_le hδ _).trans ?_
    rw [hval, mul_comm Dτ]
    exact mul_le_mul_of_nonneg_left (by rw [← hval]; exact hdβ)
      (Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _)
  have hUm : MeasurableSet (U : Set T.val) := U.isOpen.measurableSet
  have hAm : Measurable (T.affineCoordinate hT) :=
    (T.isOpenEmbedding_affineCoordinate hT).continuous.measurable
  have himage : T.affineCoordinate hT '' (U : Set T.val) ⊆ lieBall γ R := by
    rintro _ ⟨u, hu, rfl⟩
    exact haff u hu
  have hexp : Dτ * Real.exp (c * σ) =
      Cd ^ β * Real.exp (n * β * B) * Real.exp ((n * β + c) * σ) := by
    simp only [Dτ, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  calc ∫⁻ u in (U : Set T.val), ENNReal.ofReal (regDisc (τ * u).val ^ (-δ)) ∂μ
      ≤ ∫⁻ u in (U : Set T.val), ENNReal.ofReal Dτ * f (T.affineCoordinate hT u) ∂μ :=
        setLIntegral_mono' hUm hpt
    _ = ENNReal.ofReal Dτ * ∫⁻ x, f x ∂((μ.restrict (U : Set T.val)).map
          (T.affineCoordinate hT)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_map hf hAm]
    _ = ENNReal.ofReal Dτ * ((c₀ : ℝ≥0∞) *
          ∫⁻ x in T.affineCoordinate hT '' (U : Set T.val), f x ∂ξ) := by
        rw [hmap, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    _ ≤ ENNReal.ofReal Dτ * ((c₀ : ℝ≥0∞) * ∫⁻ x in lieBall γ R, f x ∂ξ) := by
        gcongr
    _ ≤ ENNReal.ofReal Dτ * ((c₀ : ℝ≥0∞) *
          (ENNReal.ofReal (C * Real.exp (c * σ)) * I₁)) := by
        gcongr
        exact htr τ.val (by
          have hm : τ.val ∈ glCentralizer γ := hT.symm ▸ τ.property
          rw [glCentralizer_eq_centralizer] at hm
          have h := congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp hm)
          exact h)
    _ = ENNReal.ofReal (Cd ^ β * Real.exp (n * β * B) * c₀ * C * I₁.toReal *
          Real.exp ((n * β + c) * σ)) := by
        rw [← ENNReal.ofReal_toReal hI₁.ne, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1
        linear_combination (c₀ * C * I₁.toReal : ℝ) * hexp

/-- Logarithmic moments of the discriminant over translates of a compact open subgroup grow
polynomially in the height of the translate. -/
private theorem exists_setLIntegral_log_pow_le (hn : 0 < n) (T : WeylTorus F n)
    (μ : Measure T.val) [μ.IsHaarMeasure] (U : OpenSubgroup T.val)
    (hU : IsCompact (U : Set T.val)) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : T.val,
      ∫⁻ u in (U : Set T.val), ENNReal.ofReal ((1 + |Real.log (regDisc (τ * u).val)|) ^ N) ∂μ ≤
        ENNReal.ofReal (K * (1 + matrixHeight F n τ.val) ^ N) := by
  obtain ⟨δ, C₁, c₁, hδ, hC₁, hc₁, h1⟩ := exists_setLIntegral_regDisc_rpow_neg_le hn T μ U hU
  obtain ⟨C', a', hC', ha', hreg⟩ := exists_regDisc_le (F := F) hn
  have hσc : Continuous fun u : T.val => matrixHeight F n u.val :=
    (continuous_matrixHeight' hn).comp continuous_subtype_val
  obtain ⟨B, hB⟩ := hU.bddAbove_image hσc.continuousOn
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  have hBu (u : T.val) (hu : u ∈ (U : Set T.val)) : matrixHeight F n u.val ≤ B' :=
    (hB ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  set A₀ := Real.log (max 1 C')
  have hA₀ : 0 ≤ A₀ := Real.log_nonneg (le_max_left _ _)
  set A := A₀ + a' * B' + a'
  have hA : 0 ≤ A := add_nonneg (add_nonneg hA₀ (mul_nonneg ha' hB')) ha'
  obtain ⟨K, hK, hRL⟩ := exists_one_add_abs_log_pow_le hA hc₁ hδ N
  have hUm : MeasurableSet (U : Set T.val) := U.isOpen.measurableSet
  have hUfin : μ (U : Set T.val) ≠ ∞ := hU.measure_lt_top.ne
  refine ⟨K * ((μ (U : Set T.val)).toReal + C₁),
    mul_nonneg hK (add_nonneg ENNReal.toReal_nonneg hC₁), fun τ => ?_⟩
  set σ := matrixHeight F n τ.val
  have hσ : 0 ≤ σ := matrixHeight_nonneg _
  set L := 1 + σ
  have hL : 1 ≤ L := le_add_of_nonneg_right hσ
  have hKL : 0 ≤ K * L ^ N := mul_nonneg hK (pow_nonneg (zero_le_one.trans hL) _)
  set e := Real.exp (-(c₁ * (L - 1)))
  have hpt (u : T.val) (hu : u ∈ (U : Set T.val)) :
      ENNReal.ofReal ((1 + |Real.log (regDisc (τ * u).val)|) ^ N) ≤
        ENNReal.ofReal (K * L ^ N) *
          (1 + ENNReal.ofReal e * ENNReal.ofReal (regDisc (τ * u).val ^ (-δ))) := by
    have hΦ : regDisc (τ * u).val ≤ Real.exp (A * L) := by
      refine (hreg _).trans ?_
      have hσu : matrixHeight F n (τ * u).val ≤ σ + B' :=
        (matrixHeight_mul_le _ _).trans (add_le_add le_rfl (hBu u hu))
      calc C' * Real.exp (a' * matrixHeight F n (τ * u).val)
          ≤ max 1 C' * Real.exp (a' * (σ + B')) :=
            mul_le_mul (le_max_right _ _)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσu ha'))
              (Real.exp_pos _).le (zero_le_one.trans (le_max_left _ _))
        _ = Real.exp (A₀ + a' * (σ + B')) := by
            rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
        _ ≤ Real.exp (A * L) := by
            apply Real.exp_le_exp.mpr
            simp only [A, L]
            nlinarith [mul_nonneg hA₀ hσ, mul_nonneg (mul_nonneg ha' hB') hσ, mul_nonneg ha' hσ]
    have h := hRL L _ hL (regDisc_nonneg _) hΦ
    have hprod : 0 ≤ e * regDisc (τ * u).val ^ (-δ) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (regDisc_nonneg _) _)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add zero_le_one hprod, ← ENNReal.ofReal_mul hKL]
    exact ENNReal.ofReal_le_ofReal h
  have he : e * (C₁ * Real.exp (c₁ * σ)) = C₁ := by
    simp only [e, L]
    rw [mul_left_comm, ← Real.exp_add, show -(c₁ * (1 + σ - 1)) + c₁ * σ = 0 by ring,
      Real.exp_zero, mul_one]
  calc ∫⁻ u in (U : Set T.val), ENNReal.ofReal ((1 + |Real.log (regDisc (τ * u).val)|) ^ N) ∂μ
      ≤ ∫⁻ u in (U : Set T.val), ENNReal.ofReal (K * L ^ N) *
          (1 + ENNReal.ofReal e * ENNReal.ofReal (regDisc (τ * u).val ^ (-δ))) ∂μ :=
        setLIntegral_mono' hUm hpt
    _ = ENNReal.ofReal (K * L ^ N) * (μ (U : Set T.val) + ENNReal.ofReal e *
          ∫⁻ u in (U : Set T.val), ENNReal.ofReal (regDisc (τ * u).val ^ (-δ)) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          setLIntegral_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (K * L ^ N) * (μ (U : Set T.val) + ENNReal.ofReal e *
          ENNReal.ofReal (C₁ * Real.exp (c₁ * σ))) := by
        gcongr
        exact h1 τ
    _ = ENNReal.ofReal (K * ((μ (U : Set T.val)).toReal + C₁) * L ^ N) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, he]
        conv_lhs => rw [← ENNReal.ofReal_toReal hUfin]
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hC₁, ← ENNReal.ofReal_mul hKL]
        congr 1
        ring

private theorem measurable_log_pow_mul_rpow_neg (hn : 0 < n) (T : WeylTorus F n) (N : ℕ)
    (s : ℝ) :
    Measurable fun t : T.val => (1 + |Real.log (regDisc t.val)|) ^ N *
      (1 + matrixHeight F n t.val) ^ (-s) :=
  ((measurable_const.add (continuous_abs.measurable.comp
      (Real.measurable_log.comp (measurable_regDisc.comp measurable_subtype_coe)))).pow_const
        N).mul
    ((measurable_const.add
      ((continuous_matrixHeight' hn).comp continuous_subtype_val).measurable).pow_const (-s))

/-- Averaging over a compact open subgroup turns the logarithmic moment bound into finiteness
of the weighted torus integral. -/
private theorem exists_lintegral_log_pow_mul_rpow_neg_lt_top (hn : 0 < n) (T : WeylTorus F n)
    (μ : Measure T.val) [μ.IsHaarMeasure] (N : ℕ) :
    ∃ d : ℕ, ∀ s : ℝ, (d : ℝ) < s →
      ∫⁻ t, ENNReal.ofReal ((1 + |Real.log (regDisc t.val)|) ^ N *
        (1 + matrixHeight F n t.val) ^ (-s)) ∂μ < ∞ := by
  obtain ⟨γ, hγ, hT⟩ := T.property
  have : T2Space F := LocalFieldTopology.t2Space F
  have : T2Space (GeneralLinear n F) := LocalFieldTopology.generalLinear_t2Space F n
  have : LocallyCompactSpace (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  have hTc : IsClosed (T.val : Set (GeneralLinear n F)) := by
    rw [← hT, glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace T.val := hTc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology T.val := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hK : HasLargestCompactOpenSubgroup T.val :=
    hT ▸ regularCentralizer_hasLargestCompactOpenSubgroup F n γ hγ
  obtain ⟨U, hU, -⟩ := hK
  obtain ⟨K, hK0, hlog⟩ := exists_setLIntegral_log_pow_le hn T μ U hU N
  obtain ⟨D, hD⟩ := exists_integrable_matrixHeight_rpow_neg hn T μ
  have hσc : Continuous fun u : T.val => matrixHeight F n u.val :=
    (continuous_matrixHeight' hn).comp continuous_subtype_val
  obtain ⟨B, hB⟩ := hU.bddAbove_image hσc.continuousOn
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  have hBu (u : T.val) (hu : u ∈ (U : Set T.val)) : matrixHeight F n u.val ≤ B' :=
    (hB ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  refine ⟨D + N, fun s hs => ?_⟩
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg _) hs.le
  have hsN : (D : ℝ) < s - N := by push_cast at hs; linarith
  set Φ : T.val → ℝ≥0∞ := fun t => ENNReal.ofReal ((1 + |Real.log (regDisc t.val)|) ^ N *
    (1 + matrixHeight F n t.val) ^ (-s)) with hΦdef
  have hΦm : Measurable Φ :=
    ENNReal.measurable_ofReal.comp (measurable_log_pow_mul_rpow_neg hn T N s)
  have hUm : MeasurableSet (U : Set T.val) := U.isOpen.measurableSet
  have hU0 : μ (U : Set T.val) ≠ 0 := U.isOpen.measure_ne_zero μ ⟨1, U.one_mem⟩
  have hswap : μ (U : Set T.val) * ∫⁻ t, Φ t ∂μ =
      ∫⁻ t, ∫⁻ u in (U : Set T.val), Φ (t * u) ∂μ ∂μ := by
    calc μ (U : Set T.val) * ∫⁻ t, Φ t ∂μ
        = ∫⁻ u in (U : Set T.val), ∫⁻ t, Φ t ∂μ ∂μ := by rw [setLIntegral_const, mul_comm]
      _ = ∫⁻ u in (U : Set T.val), ∫⁻ t, Φ (t * u) ∂μ ∂μ := by
          congr 1
          funext u
          have hcomm : (fun t => Φ (t * u)) = fun t => Φ (u * t) :=
            funext fun t => by rw [torus_mul_comm T t u]
          rw [hcomm]
          exact (lintegral_mul_left_eq_self Φ u).symm
      _ = ∫⁻ t, ∫⁻ u in (U : Set T.val), Φ (t * u) ∂μ ∂μ :=
          lintegral_lintegral_swap ((hΦm.comp (measurable_snd.mul measurable_fst)).aemeasurable)
  have hinner (t : T.val) : ∫⁻ u in (U : Set T.val), Φ (t * u) ∂μ ≤
      ENNReal.ofReal (K * (1 + B') ^ s * (1 + matrixHeight F n t.val) ^ (-(s - N))) := by
    set σ := matrixHeight F n t.val
    have hσ : 0 ≤ σ := matrixHeight_nonneg _
    have h1σ : 0 < 1 + σ := by linarith
    have hc : 0 ≤ (1 + B') ^ s * (1 + σ) ^ (-s) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg h1σ.le _)
    have hpt (u : T.val) (hu : u ∈ (U : Set T.val)) : Φ (t * u) ≤
        ENNReal.ofReal ((1 + B') ^ s * (1 + σ) ^ (-s)) *
          ENNReal.ofReal ((1 + |Real.log (regDisc (t * u).val)|) ^ N) := by
      have hh : σ ≤ B' + matrixHeight F n (t * u).val := by
        have h := matrixHeight_mul_le (F := F) (n := n) (t * u).val (u⁻¹).val
        rw [← Subgroup.coe_mul, mul_inv_cancel_right] at h
        have hinv := hBu u⁻¹ (U.inv_mem hu)
        linarith
      have hd := rpow_neg_le_of_height_le_add hσ (matrixHeight_nonneg _) hB' hs0 hh
      rw [← ENNReal.ofReal_mul hc]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm ((1 + B') ^ s * (1 + σ) ^ (-s))]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    calc ∫⁻ u in (U : Set T.val), Φ (t * u) ∂μ
        ≤ ∫⁻ u in (U : Set T.val), ENNReal.ofReal ((1 + B') ^ s * (1 + σ) ^ (-s)) *
            ENNReal.ofReal ((1 + |Real.log (regDisc (t * u).val)|) ^ N) ∂μ :=
          setLIntegral_mono' hUm hpt
      _ = ENNReal.ofReal ((1 + B') ^ s * (1 + σ) ^ (-s)) *
            ∫⁻ u in (U : Set T.val),
              ENNReal.ofReal ((1 + |Real.log (regDisc (t * u).val)|) ^ N) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((1 + B') ^ s * (1 + σ) ^ (-s)) *
            ENNReal.ofReal (K * (1 + σ) ^ N) := by
          gcongr
          exact hlog t
      _ = ENNReal.ofReal (K * (1 + B') ^ s * (1 + σ) ^ (-(s - N))) := by
          rw [← ENNReal.ofReal_mul hc]
          congr 1
          rw [show -(s - N) = -s + (N : ℝ) by ring, Real.rpow_add h1σ, Real.rpow_natCast]
          ring
  have hfin : ∫⁻ t, ENNReal.ofReal (K * (1 + B') ^ s *
      (1 + matrixHeight F n t.val) ^ (-(s - N))) ∂μ < ∞ :=
    ((hD (s - N) hsN).const_mul (K * (1 + B') ^ s)).lintegral_lt_top
  have hprod : μ (U : Set T.val) * ∫⁻ t, Φ t ∂μ < ∞ := by
    rw [hswap]
    exact (lintegral_mono hinner).trans_lt hfin
  exact ENNReal.lt_top_of_mul_ne_top_right hprod.ne hU0

end Group

/-- On a positive-rank rational maximal torus `T` with Haar measure `μ`, for every `N` there is
`d` such that `(1 + |log |D(t)||) ^ N * (1 + height t) ^ (-s)` is integrable over the regular
points of `T` for every `s > d`.  Here `D` is the Weyl discriminant, `|·|` the normalized
absolute value of `F`, and the height is the logarithmic matrix height. -/
def WeylTorusLogDiscriminantIntegrabilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ), 0 < n →
    ∀ [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
      (T : WeylTorus F n) (μ : Measure T.val) [μ.IsHaarMeasure] (N : ℕ),
      ∃ d : ℕ, ∀ s : ℝ, (d : ℝ) < s →
        IntegrableOn (fun t : T.val =>
          (1 + |Real.log (LocalField.residueNormalizedAbsoluteValue F
            (weylDiscriminant t.val))|) ^ N * (1 + matrixHeight F n t.val) ^ (-s))
          T.regularPoints μ

theorem integrableOn_log_weylDiscriminant_mul_rpow_neg :
    WeylTorusLogDiscriminantIntegrabilityStatement.{u} := by
  intro F _ _ _ _ n hn _ _ T μ _ N
  obtain ⟨d, hd⟩ := exists_lintegral_log_pow_mul_rpow_neg_lt_top hn T μ N
  refine ⟨d, fun s hs => ?_⟩
  have hnn (t : T.val) : 0 ≤ (1 + |Real.log (regDisc t.val)|) ^ N *
      (1 + matrixHeight F n t.val) ^ (-s) :=
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (matrixHeight_nonneg _)) _)
  have hi : Integrable (fun t : T.val => (1 + |Real.log (regDisc t.val)|) ^ N *
      (1 + matrixHeight F n t.val) ^ (-s)) μ :=
    ⟨(measurable_log_pow_mul_rpow_neg hn T N s).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ hnn)).mpr (hd s hs)⟩
  have hreg : MeasurableSet T.regularPoints :=
    ((regularSemisimpleOpenConull F n).1.preimage continuous_subtype_val).measurableSet
  refine hi.integrableOn.congr_fun (fun t ht => ?_) hreg
  simp only [regDisc, Set.indicator_of_mem
    (show t.val ∈ {g : GeneralLinear n F | IsRegularSemisimple g} from ht)]

end Langlands.BaseChange.WeylTorus
