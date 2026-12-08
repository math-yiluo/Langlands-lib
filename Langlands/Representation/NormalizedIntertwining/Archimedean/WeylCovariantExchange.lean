import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviInvariantExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.ParabolicNormalizer
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationScaling
import Langlands.Representation.Plancherel.CovariantIwasawaExchange

/-! # Exchanging the forward and reverse radical integrals of a Levi-covariant function -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean
open scoped ENNReal NNReal

variable {F : Type} [RCLike F]

local instance glBorelWC {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpaceWC {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance unitsBorelWC : MeasurableSpace (Fˣ) := borel _
local instance unitsBorelSpaceWC : BorelSpace (Fˣ) := ⟨rfl⟩
local instance unitsSecondCountableWC : SecondCountableTopology (Fˣ) :=
  (show Topology.IsEmbedding (Units.val : Fˣ → F) from
    Units.isEmbedding_val₀).isInducing.secondCountableTopology
local instance matrixSecondCountableWC {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance matrixLocallyCompactWC {n : ℕ} :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
local instance glSecondCountableWC {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance glLocallyCompactWC {n : ℕ} : LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace
local instance compactSpaceWC {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  isCompact_iff_compactSpace.mp (Stages.isCompact_unitaryCompact' n)
local instance targetBorelWC {n : ℕ} (A : BlockShape n) (τ : Equiv.Perm (Fin A.length)) :
    MeasurableSpace (targetRadical F A τ) := borel _
local instance targetBorelSpaceWC {n : ℕ} (A : BlockShape n) (τ : Equiv.Perm (Fin A.length)) :
    BorelSpace (targetRadical F A τ) := ⟨rfl⟩
local instance unipotentBorelWC {n : ℕ} (A : BlockShape n) :
    MeasurableSpace (A.unipotentSubgroup F) := borel _
local instance unipotentBorelSpaceWC {n : ℕ} (A : BlockShape n) :
    BorelSpace (A.unipotentSubgroup F) := ⟨rfl⟩

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))


/-- The scaling factors `|det m_i|^{n_j} / |det m_j|^{n_i}` are multiplicative in `m`. -/
theorem orderedBlockScale_mul {n : ℕ} (A : BlockShape n) (m m' : A.Levi F) (i j : Fin A.length) :
    orderedBlockScale A (m * m') i j = orderedBlockScale A m i j * orderedBlockScale A m' i j := by
  simp only [orderedBlockScale, Pi.mul_apply, Units.val_mul, Matrix.det_mul, norm_mul, mul_pow]
  rw [← Real.toNNReal_mul (by positivity), mul_div_mul_comm]

theorem orderedBlockScale_pos {n : ℕ} (A : BlockShape n) (m : A.Levi F) (i j : Fin A.length) :
    0 < orderedBlockScale A m i j := by
  have hdet : ∀ k, 0 < ‖((m k : Langlands.GeneralLinear (A.size k) F) :
      Matrix (Fin (A.size k)) (Fin (A.size k)) F).det‖ := fun k =>
    norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero
  unfold orderedBlockScale
  exact Real.toNNReal_pos.mpr (div_pos (pow_pos (pow_pos (hdet i) _) _) (pow_pos (pow_pos (hdet j) _) _))

/-- The scaling of the target radical `w⁻¹ U_{σB} w` under conjugation by the Levi of `B`. -/
def targetScale (m : B.Levi F) : ℝ≥0 :=
  ∏ ij : Subtype fun _ : (permutedShape B σ).UpperPair => True,
    orderedBlockScale (permutedShape B σ) (permutedLevi B σ m) ij.val.val.1 ij.val.val.2

/-- The scaling of the forward coordinates under conjugation by the Levi of `B`. -/
def forwardScale (m : B.Levi F) : ℝ≥0 :=
  ∏ ij : InvertedPair B σ,
    orderedBlockScale (permutedShape B σ) (permutedLevi B σ m) ij.val.val.1 ij.val.val.2

theorem targetScale_mul (m m' : B.Levi F) :
    targetScale B σ (m * m') = targetScale B σ m * targetScale B σ m' := by
  simp only [targetScale, permutedLevi_mul, orderedBlockScale_mul, Finset.prod_mul_distrib]

theorem forwardScale_mul (m m' : B.Levi F) :
    forwardScale B σ (m * m') = forwardScale B σ m * forwardScale B σ m' := by
  simp only [forwardScale, permutedLevi_mul, orderedBlockScale_mul, Finset.prod_mul_distrib]

variable [MeasurableSpace F] [BorelSpace F]

/-- Reindexing the blocks along `σ` carries the product of the measures `borelHaar` of the blocks
of `B` to that of `σB`. -/
theorem lintegral_pi_borelHaar_permuted (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT]
    (μ : Measure F) [μ.IsAddHaarMeasure] (H : (permutedShape B σ).Levi F → ℝ≥0∞) :
    ∫⁻ m', H m' ∂(Measure.pi fun i => borelHaar μT μ ((permutedShape B σ).size i)) =
      ∫⁻ m, H (permutedLevi B σ m) ∂(Measure.pi fun i => borelHaar μT μ (B.size i)) := by
  have hmp := measurePreserving_piCongrLeft
    (fun j : Fin B.length => borelHaar μT μ (B.size j)) (σ⁻¹ : Equiv.Perm (Fin B.length))
  exact ((hmp.symm _).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) H).symm

/-- Conjugation by `m⁻¹ ∈ M` scales the target radical coordinates by `targetScale m`. -/
theorem lintegral_target_conj (μ : Measure F) [μ.IsAddHaarMeasure] (m : B.Levi F)
    (f : Langlands.GeneralLinear N F → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f ((B.leviEmbedding F m)⁻¹ * ((weylRepresentative F B σ)⁻¹ *
        scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ) *
          B.leviEmbedding F m)
        ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ) =
      (targetScale B σ m : ℝ≥0∞) * ∫⁻ x, f ((weylRepresentative F B σ)⁻¹ *
        scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ)
        ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ) :=
  lintegral_conjPatternPoint (permutedShape B σ) (fun _ => True) μ (weylRepresentative F B σ)
    (B.leviEmbedding F m) (permutedLevi B σ m) (weylRepresentative_conj_permutedLevi B σ m) f hf

omit [MeasurableSpace F] [BorelSpace F] in
theorem forwardRadicalPoint_eq (y : InversionCoordinates B σ → F) :
    forwardRadicalPoint B σ y = (weylRepresentative F B σ)⁻¹ *
      scalarRadicalPattern (permutedShape B σ) (fun ij => σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1) y *
        weylRepresentative F B σ := by
  rw [forwardRadicalPoint, MulAut.conj_apply, inv_inv]
  rfl

/-- Conjugation by `m⁻¹ ∈ M` scales the forward coordinates by `forwardScale m`. -/
theorem lintegral_forward_conj (μ : Measure F) [μ.IsAddHaarMeasure] (m : B.Levi F)
    (f : Langlands.GeneralLinear N F → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f ((B.leviEmbedding F m)⁻¹ * forwardRadicalPoint B σ y * B.leviEmbedding F m)
        ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) =
      (forwardScale B σ m : ℝ≥0∞) * ∫⁻ y, f (forwardRadicalPoint B σ y)
        ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) := by
  simp only [forwardRadicalPoint_eq]
  exact lintegral_conjPatternPoint (permutedShape B σ) (fun ij => σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1) μ
    (weylRepresentative F B σ) (B.leviEmbedding F m) (permutedLevi B σ m)
    (weylRepresentative_conj_permutedLevi B σ m) f hf

/-- **A normalizing function for the Weyl-conjugated parabolic `Q = M U'`**, in the coordinates
`q = m u'(x)` with the weight `targetScale`. -/
theorem exists_target_normalizer (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT]
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ ζ : Langlands.GeneralLinear N F → ℝ≥0, Continuous ζ ∧ ∀ g,
      ∫⁻ m, (targetScale B σ m : ℝ≥0∞) * ∫⁻ x, (ζ (B.leviEmbedding F m *
        ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ) *
            g) : ℝ≥0∞)
        ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ)
        ∂(Measure.pi fun i => borelHaar μT μ (B.size i)) = 1 := by
  obtain ⟨ζ', hζ'c, hζ'⟩ := exists_parabolic_normalizer (permutedShape B σ) μT μ
  set w := weylRepresentative F B σ with hw
  refine ⟨fun g => ζ' (w * g * w⁻¹),
    hζ'c.comp ((continuous_const.mul continuous_id).mul continuous_const), fun g => ?_⟩
  have h := hζ' (w * g * w⁻¹)
  rw [lintegral_pi_borelHaar_permuted B σ μT μ (fun m' => ∫⁻ x,
    (ζ' (scalarRadicalPattern (permutedShape B σ) (fun _ => True) x *
      (permutedShape B σ).leviEmbedding F m' * (w * g * w⁻¹)) : ℝ≥0∞)
    ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ))] at h
  rw [← h]
  refine lintegral_congr fun m => ?_
  have hf : Measurable fun y : Langlands.GeneralLinear N F =>
      (ζ' (w * (B.leviEmbedding F m * y * g) * w⁻¹) : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp (hζ'c.comp (((continuous_const.mul
      ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)))).measurable
  have hc := lintegral_target_conj B σ μ m
    (fun y => (ζ' (w * (B.leviEmbedding F m * y * g) * w⁻¹) : ℝ≥0∞)) hf
  beta_reduce at hc
  rw [← hw] at hc
  rw [← hc]
  refine lintegral_congr fun x => ?_
  congr 2
  rw [← weylRepresentative_conj_permutedLevi B σ m, ← hw]
  group

/-! ### The covariant cutoff -/

section Cutoff

variable (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT] (μ : Measure F)
  [μ.IsAddHaarMeasure] (ζ : Langlands.GeneralLinear N F → ℝ≥0)

/-- The cutoff `φ(g) = ∫_M χ(m) ∫ ζ(m n(y) g) dy dm`, with `n(y)` the forward radical points and
`χ = targetScale`. -/
def weylCutoff (g : Langlands.GeneralLinear N F) : ℝ≥0∞ :=
  ∫⁻ m, (targetScale B σ m : ℝ≥0∞) * ∫⁻ y, (ζ (B.leviEmbedding F m * forwardRadicalPoint B σ y * g) :
    ℝ≥0∞) ∂(Measure.pi fun _ : InversionCoordinates B σ => μ)
    ∂(Measure.pi fun i => borelHaar μT μ (B.size i))

omit [MeasurableSpace F] [BorelSpace F] [μT.IsHaarMeasure] [SigmaFinite μT] [μ.IsAddHaarMeasure] in
theorem continuous_targetScale : Continuous (targetScale (F := F) B σ) := by
  have hv : ∀ k, Continuous fun m : B.Levi F =>
      ((m k : Langlands.GeneralLinear (B.size k) F) : Matrix (Fin (B.size k)) (Fin (B.size k)) F) :=
    fun k => Units.continuous_val.comp (continuous_apply k)
  unfold targetScale orderedBlockScale permutedLevi
  refine continuous_finsetProd _ fun ij _ => ?_
  refine continuous_real_toNNReal.comp (Continuous.div ?_ ?_ ?_)
  · exact (((hv _).matrix_det.norm.pow _).pow _)
  · exact (((hv _).matrix_det.norm.pow _).pow _)
  · intro m
    refine pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ?_))
    exact (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _) |>.ne_zero

theorem measurable_weylCutoff (hζ : Continuous ζ) : Measurable (weylCutoff B σ μT μ ζ) := by
  have hι : Measurable (B.leviEmbedding F) := (B.leviEmbeddingContinuous F).continuous.measurable
  have hfwd := measurable_forwardRadicalPoint (F := F) B σ
  have hζm : Measurable fun g => (ζ g : ℝ≥0∞) := (ENNReal.continuous_coe.comp hζ).measurable
  have h3 : Measurable fun q : (Langlands.GeneralLinear N F × B.Levi F) × (InversionCoordinates B σ → F) =>
      (ζ (B.leviEmbedding F q.1.2 * forwardRadicalPoint B σ q.2 * q.1.1) : ℝ≥0∞) :=
    hζm.comp (((hι.comp (measurable_snd.comp measurable_fst)).mul (hfwd.comp measurable_snd)).mul
      (measurable_fst.comp measurable_fst))
  have h2 : Measurable fun q : Langlands.GeneralLinear N F × B.Levi F =>
      (targetScale B σ q.2 : ℝ≥0∞) * ∫⁻ y, (ζ (B.leviEmbedding F q.2 * forwardRadicalPoint B σ y *
        q.1) : ℝ≥0∞) ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) :=
    ((ENNReal.continuous_coe.comp (continuous_targetScale B σ)).measurable.comp measurable_snd).mul
      h3.lintegral_prod_right'
  exact h2.lintegral_prod_right'

omit [MeasurableSpace F] [BorelSpace F] [μT.IsHaarMeasure] [SigmaFinite μT] [μ.IsAddHaarMeasure] in
theorem targetScale_one : targetScale (F := F) B σ 1 = 1 := by
  have h := targetScale_mul (F := F) B σ 1 1
  rw [mul_one] at h
  have hpos : targetScale (F := F) B σ 1 ≠ 0 := by
    unfold targetScale
    refine Finset.prod_ne_zero_iff.mpr fun ij _ => (orderedBlockScale_pos _ _ _ _).ne'
  exact ((mul_eq_left₀ hpos).mp h.symm)

omit [MeasurableSpace F] [BorelSpace F] [μT.IsHaarMeasure] [SigmaFinite μT] [μ.IsAddHaarMeasure] in
theorem targetScale_mul_inv (m : B.Levi F) :
    targetScale (F := F) B σ m * targetScale B σ m⁻¹ = 1 := by
  rw [← targetScale_mul, mul_inv_cancel, targetScale_one]

/-- **Covariance of the cutoff**: `φ(m₀ g) = cV(m₀) χ(m₀⁻¹) φ(g)`. -/
theorem weylCutoff_mul (hζ : Continuous ζ) (m₀ : B.Levi F) (x : Langlands.GeneralLinear N F) :
    weylCutoff B σ μT μ ζ (B.leviEmbedding F m₀ * x) =
      (forwardScale B σ m₀ : ℝ≥0∞) * (targetScale B σ m₀⁻¹ : ℝ≥0∞) *
        weylCutoff B σ μT μ ζ x := by
  have hι : Measurable (B.leviEmbedding F) := (B.leviEmbeddingContinuous F).continuous.measurable
  have hζm : Measurable fun g => (ζ g : ℝ≥0∞) := (ENNReal.continuous_coe.comp hζ).measurable
  set I : B.Levi F → ℝ≥0∞ := fun m => ∫⁻ y, (ζ (B.leviEmbedding F m * forwardRadicalPoint B σ y *
    x) : ℝ≥0∞) ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) with hIdef
  have hI : ∀ m : B.Levi F, ∫⁻ y, (ζ (B.leviEmbedding F m * forwardRadicalPoint B σ y *
      (B.leviEmbedding F m₀ * x)) : ℝ≥0∞) ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) =
      forwardScale B σ m₀ * I (m * m₀) := by
    intro m
    have hF : Measurable fun g : Langlands.GeneralLinear N F =>
        (ζ (B.leviEmbedding F (m * m₀) * g * x) : ℝ≥0∞) :=
      hζm.comp ((measurable_const_mul _).mul_const _)
    have h := lintegral_forward_conj B σ μ m₀ _ hF
    beta_reduce at h
    rw [← h]
    refine lintegral_congr fun y => ?_
    congr 2
    rw [map_mul]
    group
  have hIm : Measurable I := by
    have h3 : Measurable fun q : B.Levi F × (InversionCoordinates B σ → F) =>
        (ζ (B.leviEmbedding F q.1 * forwardRadicalPoint B σ q.2 * x) : ℝ≥0∞) :=
      hζm.comp (((hι.comp measurable_fst).mul
        ((measurable_forwardRadicalPoint B σ).comp measurable_snd)).mul_const _)
    exact h3.lintegral_prod_right'
  have hχ : Measurable fun m : B.Levi F => (targetScale B σ m : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp (continuous_targetScale B σ)).measurable
  have : (Measure.pi fun i => borelHaar μT μ (B.size i)).IsMulRightInvariant :=
    Measure.pi.isMulRightInvariant _
  unfold weylCutoff
  simp only [hI]
  calc ∫⁻ m, (targetScale B σ m : ℝ≥0∞) * (forwardScale B σ m₀ * I (m * m₀))
        ∂(Measure.pi fun i => borelHaar μT μ (B.size i))
      = ∫⁻ m, (forwardScale B σ m₀ : ℝ≥0∞) * (targetScale B σ m₀⁻¹ : ℝ≥0∞) *
          ((targetScale B σ (m * m₀) : ℝ≥0∞) * I (m * m₀))
          ∂(Measure.pi fun i => borelHaar μT μ (B.size i)) := by
        refine lintegral_congr fun m => ?_
        have hm : targetScale B σ m = targetScale B σ (m * m₀) * targetScale B σ m₀⁻¹ := by
          rw [← targetScale_mul, mul_inv_cancel_right]
        rw [hm, ENNReal.coe_mul]
        ring
    _ = (forwardScale B σ m₀ : ℝ≥0∞) * (targetScale B σ m₀⁻¹ : ℝ≥0∞) *
          ∫⁻ m, (targetScale B σ (m * m₀) : ℝ≥0∞) * I (m * m₀)
          ∂(Measure.pi fun i => borelHaar μT μ (B.size i)) :=
        lintegral_const_mul _ ((hχ.mul hIm).comp (measurable_mul_const m₀))
    _ = _ := by
        rw [lintegral_mul_right_eq_self (fun m => (targetScale B σ m : ℝ≥0∞) * I m) m₀]

/-- **Normalization of the cutoff along the common radical**: if `ζ` normalizes the parabolic
`Q = M U'` in the coordinates `m u'(x)` with the weight `targetScale`, then
`∫ φ(a(z) g) dz = 1` for the common radical points `a(z)`. -/
theorem lintegral_weylCutoff (hζ : Continuous ζ)
    (hζ1 : ∀ g, ∫⁻ m, (targetScale B σ m : ℝ≥0∞) * ∫⁻ x, (ζ (B.leviEmbedding F m *
        ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ) *
            g) : ℝ≥0∞)
        ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ)
        ∂(Measure.pi fun i => borelHaar μT μ (B.size i)) = 1)
    (g : Langlands.GeneralLinear N F) :
    ∫⁻ z, weylCutoff B σ μT μ ζ (commonRadicalPoint B σ z * g)
      ∂(Measure.pi fun _ : CommonRadicalCoordinates B σ => μ) = 1 := by
  have hι : Measurable (B.leviEmbedding F) := (B.leviEmbeddingContinuous F).continuous.measurable
  have hζm : Measurable fun g => (ζ g : ℝ≥0∞) := (ENNReal.continuous_coe.comp hζ).measurable
  have hfwd := measurable_forwardRadicalPoint (F := F) B σ
  have hcom := measurable_commonRadicalPoint (F := F) B σ
  have hχ : Measurable fun m : B.Levi F => (targetScale B σ m : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp (continuous_targetScale B σ)).measurable
  -- the inner integral over the forward and common coordinates is an integral over `U'`
  have hinner : ∀ m : B.Levi F, ∫⁻ z, ∫⁻ y, (ζ (B.leviEmbedding F m * forwardRadicalPoint B σ y *
      (commonRadicalPoint B σ z * g)) : ℝ≥0∞) ∂(Measure.pi fun _ : InversionCoordinates B σ => μ)
      ∂(Measure.pi fun _ : CommonRadicalCoordinates B σ => μ) =
      ∫⁻ x, (ζ (B.leviEmbedding F m * ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x *
            weylRepresentative F B σ) * g) : ℝ≥0∞)
        ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ) := by
    intro m
    have hF : Measurable fun u : Langlands.GeneralLinear N F =>
        (ζ (B.leviEmbedding F m * u * g) : ℝ≥0∞) :=
      hζm.comp ((measurable_const_mul _).mul_const _)
    have hba := targetRadicalMeasure_map_forward_mul_common B σ μ 1
    rw [one_smul] at hba
    have hu' : Measurable fun x : (permutedShape B σ).RadicalPatternEntries (fun _ => True) → F =>
        (weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ :=
      ((continuous_const.mul (continuous_scalarRadicalPattern _ _)).mul continuous_const).measurable
    have htarget := (map_scalarRadicalPattern_eq_target B σ μ).symm
    have hpm : Measurable fun p : (InversionCoordinates B σ → F) ×
        (CommonRadicalCoordinates B σ → F) =>
        forwardRadicalPoint B σ p.1 * commonRadicalPoint B σ p.2 :=
      (hfwd.comp measurable_fst).mul (hcom.comp measurable_snd)
    have h1 := Langlands.Plancherel.CovariantIwasawaExchange.lintegral_eq_of_map_eq hpm hba _ hF
    have h2 := Langlands.Plancherel.CovariantIwasawaExchange.lintegral_eq_of_map_eq hu' htarget _ hF
    rw [← h2, h1]
    have hG : Measurable fun p : (InversionCoordinates B σ → F) ×
        (CommonRadicalCoordinates B σ → F) =>
        (ζ (B.leviEmbedding F m * (forwardRadicalPoint B σ p.1 * commonRadicalPoint B σ p.2) * g) :
          ℝ≥0∞) := hF.comp hpm
    rw [lintegral_prod_symm' _ hG]
    refine lintegral_congr fun z => lintegral_congr fun y => ?_
    simp only [mul_assoc]
  unfold weylCutoff
  have hjoint : Measurable fun q : (CommonRadicalCoordinates B σ → F) × B.Levi F =>
      (targetScale B σ q.2 : ℝ≥0∞) * ∫⁻ y, (ζ (B.leviEmbedding F q.2 * forwardRadicalPoint B σ y *
        (commonRadicalPoint B σ q.1 * g)) : ℝ≥0∞)
        ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) := by
    have h3 : Measurable fun r : ((CommonRadicalCoordinates B σ → F) × B.Levi F) ×
        (InversionCoordinates B σ → F) =>
        (ζ (B.leviEmbedding F r.1.2 * forwardRadicalPoint B σ r.2 *
          (commonRadicalPoint B σ r.1.1 * g)) : ℝ≥0∞) :=
      hζm.comp (((hι.comp (measurable_snd.comp measurable_fst)).mul (hfwd.comp measurable_snd)).mul
        ((hcom.comp (measurable_fst.comp measurable_fst)).mul_const _))
    exact (hχ.comp measurable_snd).mul h3.lintegral_prod_right'
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  rw [← hζ1 g]
  refine lintegral_congr fun m => ?_
  have hzm : Measurable fun z : CommonRadicalCoordinates B σ → F => ∫⁻ y, (ζ (B.leviEmbedding F m *
      forwardRadicalPoint B σ y * (commonRadicalPoint B σ z * g)) : ℝ≥0∞)
      ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) := by
    have h3 : Measurable fun r : (CommonRadicalCoordinates B σ → F) ×
        (InversionCoordinates B σ → F) =>
        (ζ (B.leviEmbedding F m * forwardRadicalPoint B σ r.2 *
          (commonRadicalPoint B σ r.1 * g)) : ℝ≥0∞) :=
      hζm.comp ((measurable_const.mul (hfwd.comp measurable_snd)).mul
        ((hcom.comp measurable_fst).mul_const _))
    exact h3.lintegral_prod_right'
  rw [lintegral_const_mul _ hzm, hinner m]

end Cutoff

/-! ### The exchange -/

open Langlands.Plancherel.CovariantIwasawaExchange in
/-- **Exchange of the forward and reverse radical integrals** over `F = ℝ` or `ℂ`. Let `Ψ` be a
measurable function on `GL_N(F)`, invariant under left translation by the common radical points
`a(z)`, with `Ψ(m g) = ρ(m) Ψ(g)` for `m` in the block Levi `M` of `B`, where `ρ` times the scaling
of the forward coordinates is the scaling of the target radical. If `(k, x) ↦ Ψ(n(x) k)` is
integrable on `K` times the forward coordinates, for the Haar probability measure on `K`, then
`∫_K ∫ Ψ(n(x) k) dx dk = ∫_K ∫ Ψ(n'(y) k) dy dk` with the reverse radical points `n'(y)`. -/
theorem integral_exchange_weylCoordinates (μ : Measure F) [μ.IsAddHaarMeasure] [μ.IsNegInvariant]
    (Ψ : Langlands.GeneralLinear N F → ℂ) (hΨ : Measurable Ψ) (ρ : B.Levi F → ℝ≥0)
    (hρ : ∀ m, ρ m * forwardScale B σ m = targetScale B σ m)
    (hΨM : ∀ (m : B.Levi F) x, Ψ (B.leviEmbedding F m * x) = ((ρ m : ℝ) : ℂ) * Ψ x)
    (hΨa : ∀ z x, Ψ (commonRadicalPoint B σ z * x) = Ψ x)
    (hint : Integrable (fun p : unitaryCompact F N × (InversionCoordinates B σ → F) =>
        Ψ (forwardRadicalPoint B σ p.2 * p.1.val))
      ((compactHaar N).prod (Measure.pi fun _ => μ))) :
    ∫ k, ∫ x, Ψ (forwardRadicalPoint B σ x * k.val) ∂(Measure.pi fun _ => μ) ∂(compactHaar N) =
      ∫ k, ∫ y, Ψ (reverseRadicalPoint B σ y * k.val) ∂(Measure.pi fun _ => μ)
        ∂(compactHaar N) := by
  have : LocallyCompactSpace Fˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let μT : Measure Fˣ := Measure.haar
  obtain ⟨ζ, hζc, hζ1⟩ := exists_target_normalizer B σ μT μ
  set φ := weylCutoff B σ μT μ ζ with hφdef
  have hφ : Measurable φ := measurable_weylCutoff B σ μT μ ζ hζc
  have hφ1 : ∀ g, ∫⁻ z, φ (commonRadicalPoint B σ z * g)
      ∂(Measure.pi fun _ : CommonRadicalCoordinates B σ => μ) = 1 :=
    fun g => lintegral_weylCutoff B σ μT μ ζ hζc hζ1 g
  have hφM : ∀ (m : B.Levi F) g, φ (B.leviEmbedding F m * g) =
      (forwardScale B σ m : ℝ≥0∞) * (targetScale B σ m⁻¹ : ℝ≥0∞) * φ g :=
    fun m g => weylCutoff_mul B σ μT μ ζ hζc m g
  set Θ : Langlands.GeneralLinear N F → ℂ := fun x => Ψ x * ((φ x).toReal : ℂ) with hΘdef
  have hΘ : Measurable Θ := hΨ.mul (Complex.measurable_ofReal.comp hφ.ennreal_toReal)
  have hinv : ∀ (m : B.Levi F) g, Θ (B.leviEmbedding F m * g) = Θ g := by
    intro m g
    have hkey : ρ m * forwardScale B σ m * targetScale B σ m⁻¹ = 1 := by
      rw [hρ, targetScale_mul_inv]
    have hkeyC : ((ρ m : ℝ) : ℂ) * ((forwardScale B σ m : ℝ) : ℂ) *
        ((targetScale B σ m⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast hkey
    simp only [hΘdef, hΨM, hφM, ENNReal.toReal_mul, ENNReal.coe_toReal]
    push_cast
    linear_combination (Ψ g * ((φ g).toReal : ℂ)) * hkeyC
  have henorm : ∀ t : ℝ≥0∞, ‖((t.toReal : ℝ) : ℂ)‖ₑ ≤ t := by
    intro t
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hfwd := measurable_forwardRadicalPoint (F := F) B σ
  have hcom := measurable_commonRadicalPoint (F := F) B σ
  have hrev := measurable_reverseRadicalPoint (F := F) B σ
  have hu' : Measurable fun x : (permutedShape B σ).RadicalPatternEntries (fun _ => True) → F =>
      (weylRepresentative F B σ)⁻¹ *
        scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ :=
    ((continuous_const.mul (continuous_scalarRadicalPattern _ _)).mul continuous_const).measurable
  have hsrp : Measurable (scalarRadicalPattern (F := F) B (fun _ => True)) :=
    (continuous_scalarRadicalPattern _ _).measurable
  have habm : Measurable fun p : (CommonRadicalCoordinates B σ → F) ×
      (InversionCoordinates B σ → F) => commonRadicalPoint B σ p.1 * forwardRadicalPoint B σ p.2 :=
    (hcom.comp measurable_fst).mul (hfwd.comp measurable_snd)
  have hacm : Measurable fun p : (CommonRadicalCoordinates B σ → F) ×
      (InversionCoordinates (permutedShape B σ) σ⁻¹ → F) =>
      commonRadicalPoint B σ p.1 * reverseRadicalPoint B σ p.2 :=
    (hcom.comp measurable_fst).mul (hrev.comp measurable_snd)
  have hab := targetRadicalMeasure_map_common_mul_forward B σ μ 1
  rw [one_smul] at hab
  have hac := sourceRadicalMeasure_map_common_mul_reverse B σ μ 1
  rw [one_smul] at hac
  have htgt := (map_scalarRadicalPattern_eq_target B σ μ).symm
  have hsrc := (map_scalarRadicalPattern_eq_source B σ μ).symm
  -- the norm integral in the target coordinates is bounded by that of `Ψ` in forward coordinates
  have hbound : ∀ k : Langlands.GeneralLinear N F,
      ∫⁻ x, ‖Θ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ *
            k)‖ₑ
        ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ) ≤
      ∫⁻ x, ‖Ψ (forwardRadicalPoint B σ x * k)‖ₑ ∂(Measure.pi fun _ => μ) := by
    intro k
    have hF : Measurable fun g : Langlands.GeneralLinear N F => ‖Ψ (g * k)‖ₑ * φ (g * k) :=
      ((hΨ.comp (measurable_id.mul_const k)).enorm).mul (hφ.comp (measurable_id.mul_const k))
    calc ∫⁻ x, ‖Θ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ *
            k)‖ₑ
          ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ)
        ≤ ∫⁻ x, ‖Ψ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ *
            k)‖ₑ * φ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ * k)
          ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ) := by
          refine lintegral_mono fun x => ?_
          simp only [hΘdef, enorm_mul]
          gcongr
          exact henorm _
      _ = ∫⁻ p, ‖Ψ (commonRadicalPoint B σ p.1 * forwardRadicalPoint B σ p.2 * k)‖ₑ *
            φ (commonRadicalPoint B σ p.1 * forwardRadicalPoint B σ p.2 * k)
            ∂((Measure.pi fun _ : CommonRadicalCoordinates B σ => μ).prod
              (Measure.pi fun _ : InversionCoordinates B σ => μ)) :=
          (lintegral_eq_of_map_eq hu' htgt _ hF).symm.trans (lintegral_eq_of_map_eq habm hab _ hF)
      _ = ∫⁻ x, ∫⁻ z, ‖Ψ (commonRadicalPoint B σ z * forwardRadicalPoint B σ x * k)‖ₑ *
            φ (commonRadicalPoint B σ z * forwardRadicalPoint B σ x * k)
            ∂(Measure.pi fun _ : CommonRadicalCoordinates B σ => μ)
            ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) :=
          lintegral_prod_symm' _ (hF.comp habm)
      _ = ∫⁻ x, ‖Ψ (forwardRadicalPoint B σ x * k)‖ₑ ∂(Measure.pi fun _ => μ) := by
          refine lintegral_congr fun x => ?_
          simp only [mul_assoc, hΨa]
          rw [lintegral_const_mul' _ _ enorm_ne_top, hφ1, mul_one]
  -- joint integrability of `Θ` in the target coordinates
  have hΘm' : Measurable fun p : unitaryCompact F N ×
      ((permutedShape B σ).RadicalPatternEntries (fun _ => True) → F) =>
      Θ ((weylRepresentative F B σ)⁻¹ *
        scalarRadicalPattern (permutedShape B σ) (fun _ => True) p.2 * weylRepresentative F B σ *
          p.1.val) :=
    hΘ.comp ((hu'.comp measurable_snd).mul (measurable_subtype_coe.comp measurable_fst))
  have hΨfm : Measurable fun p : unitaryCompact F N × (InversionCoordinates B σ → F) =>
      Ψ (forwardRadicalPoint B σ p.2 * p.1.val) :=
    hΨ.comp ((hfwd.comp measurable_snd).mul (measurable_subtype_coe.comp measurable_fst))
  have hintX' : Integrable (fun p : unitaryCompact F N ×
      ((permutedShape B σ).RadicalPatternEntries (fun _ => True) → F) =>
      Θ ((weylRepresentative F B σ)⁻¹ *
        scalarRadicalPattern (permutedShape B σ) (fun _ => True) p.2 * weylRepresentative F B σ *
          p.1.val)) ((compactHaar N).prod (Measure.pi fun _ => μ)) := by
    refine ⟨hΘm'.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖Θ ((weylRepresentative F B σ)⁻¹ *
        scalarRadicalPattern (permutedShape B σ) (fun _ => True) p.2 * weylRepresentative F B σ *
          p.1.val)‖ₑ ∂((compactHaar N).prod (Measure.pi fun _ => μ)) < ∞
    calc ∫⁻ p, ‖Θ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) p.2 * weylRepresentative F B σ *
            p.1.val)‖ₑ ∂((compactHaar N).prod (Measure.pi fun _ => μ))
        = ∫⁻ k, ∫⁻ x, ‖Θ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ *
            k.val)‖ₑ ∂(Measure.pi fun _ => μ) ∂(compactHaar N) :=
          lintegral_prod _ hΘm'.enorm.aemeasurable
      _ ≤ ∫⁻ k, ∫⁻ x, ‖Ψ (forwardRadicalPoint B σ x * k.val)‖ₑ ∂(Measure.pi fun _ => μ)
            ∂(compactHaar N) :=
          lintegral_mono fun k => hbound k.val
      _ = ∫⁻ p, ‖Ψ (forwardRadicalPoint B σ p.2 * p.1.val)‖ₑ
            ∂((compactHaar N).prod (Measure.pi fun _ => μ)) :=
          (lintegral_prod _ hΨfm.enorm.aemeasurable).symm
      _ < ∞ := hint.2
  -- the exchange for the Levi-invariant function `Θ`
  obtain ⟨hintY', hex⟩ := integral_exchange_leviInvariant B σ μT μ Θ hΘ hinv hintX'
  -- in the target coordinates, the integral of `Θ` is that of `Ψ` in the forward coordinates
  have hD : ∀ᵐ k ∂(compactHaar (F := F) N),
      ∫ x, Θ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ *
            k.val) ∂(Measure.pi fun _ => μ) =
        ∫ x, Ψ (forwardRadicalPoint B σ x * k.val) ∂(Measure.pi fun _ => μ) := by
    filter_upwards [hintX'.prod_right_ae] with k hk
    have hFk : Measurable fun g : Langlands.GeneralLinear N F => Θ (g * k.val) :=
      hΘ.comp (measurable_id.mul_const _)
    have hW : Integrable (fun w : targetRadical F B σ => Θ ((w : Langlands.GeneralLinear N F) *
        k.val)) (targetRadicalMeasure B σ μ 1) :=
      (integrable_iff_of_map_eq hu' htgt _ hFk).mpr hk
    have hk' : Integrable (fun p : (CommonRadicalCoordinates B σ → F) ×
        (InversionCoordinates B σ → F) =>
        Θ (commonRadicalPoint B σ p.1 * forwardRadicalPoint B σ p.2 * k.val))
        ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
      (integrable_iff_of_map_eq habm hab _ hFk).mp hW
    rw [← integral_eq_of_map_eq hu' htgt _ hFk, integral_eq_of_map_eq habm hab _ hFk,
      integral_prod_symm _ hk']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hΘdef, mul_assoc]
    exact integral_mul_cutoff φ hφ hφ1 hcom Ψ hΨa _
  -- in the source coordinates, the integral of `Θ` is that of `Ψ` in the reverse coordinates
  have hD' : ∀ᵐ k ∂(compactHaar (F := F) N),
      ∫ y, Θ (scalarRadicalPattern B (fun _ => True) y * k.val) ∂(Measure.pi fun _ => μ) =
        ∫ y, Ψ (reverseRadicalPoint B σ y * k.val) ∂(Measure.pi fun _ => μ) := by
    filter_upwards [hintY'.prod_right_ae] with k hk
    have hFk : Measurable fun g : Langlands.GeneralLinear N F => Θ (g * k.val) :=
      hΘ.comp (measurable_id.mul_const _)
    have hW : Integrable (fun w : B.unipotentSubgroup F => Θ ((w : Langlands.GeneralLinear N F) *
        k.val)) (sourceRadicalMeasure B σ μ 1) :=
      (integrable_iff_of_map_eq hsrp hsrc _ hFk).mpr hk
    have hk' : Integrable (fun p : (CommonRadicalCoordinates B σ → F) ×
        (InversionCoordinates (permutedShape B σ) σ⁻¹ → F) =>
        Θ (commonRadicalPoint B σ p.1 * reverseRadicalPoint B σ p.2 * k.val))
        ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
      (integrable_iff_of_map_eq hacm hac _ hFk).mp hW
    rw [← integral_eq_of_map_eq hsrp hsrc _ hFk, integral_eq_of_map_eq hacm hac _ hFk,
      integral_prod_symm _ hk']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hΘdef, mul_assoc]
    exact integral_mul_cutoff φ hφ hφ1 hcom Ψ hΨa _
  calc ∫ k, ∫ x, Ψ (forwardRadicalPoint B σ x * k.val) ∂(Measure.pi fun _ => μ) ∂(compactHaar N)
      = ∫ k, ∫ x, Θ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) x * weylRepresentative F B σ *
            k.val) ∂(Measure.pi fun _ => μ) ∂(compactHaar N) :=
        integral_congr_ae (hD.mono fun k hk => hk.symm)
    _ = ∫ p, Θ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) p.2 * weylRepresentative F B σ *
            p.1.val) ∂((compactHaar N).prod (Measure.pi fun _ => μ)) :=
        (integral_prod _ hintX').symm
    _ = ∫ q, Θ (scalarRadicalPattern B (fun _ => True) q.2 * q.1.val)
          ∂((compactHaar N).prod (Measure.pi fun _ => μ)) := hex
    _ = ∫ k, ∫ y, Θ (scalarRadicalPattern B (fun _ => True) y * k.val) ∂(Measure.pi fun _ => μ)
          ∂(compactHaar N) := integral_prod _ hintY'
    _ = _ := integral_congr_ae hD'

end Langlands.NormalizedIntertwining.Archimedean
