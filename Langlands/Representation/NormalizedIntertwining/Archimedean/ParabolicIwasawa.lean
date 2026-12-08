import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockIwasawa
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationScaling
import Langlands.Representation.Archimedean.StageIwasawa
import Langlands.Global.ArchimedeanBlockCompactLevi

/-! # Haar measure of `GL_N(F)` in parabolic Iwasawa coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean Langlands.GroupScheme.GeneralLinear
open scoped ENNReal NNReal

variable {F : Type} [RCLike F]

local instance glBorelMeasurable'' {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpace'' {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance unitsBorelMeasurable'' : MeasurableSpace (Fˣ) := borel _
local instance unitsBorelSpace'' : BorelSpace (Fˣ) := ⟨rfl⟩
local instance unitsSecondCountable'' : SecondCountableTopology (Fˣ) :=
  (show Topology.IsEmbedding (Units.val : Fˣ → F) from
    Units.isEmbedding_val₀).isInducing.secondCountableTopology
local instance matrixSecondCountable'' {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance matrixLocallyCompact'' {n : ℕ} : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
local instance glSecondCountable'' {n : ℕ} : SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance glLocallyCompact'' {n : ℕ} : LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace
local instance compactSpace'' {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  isCompact_iff_compactSpace.mp (Stages.isCompact_unitaryCompact' n)
local instance compactSecondCountable'' {n : ℕ} : SecondCountableTopology (unitaryCompact F n) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The Haar probability measure on `K = O(n)` or `U(n)`. -/
def compactHaar (n : ℕ) : Measure (unitaryCompact F n) :=
  Measure.haarMeasure ⊤

instance (n : ℕ) : IsProbabilityMeasure (compactHaar (F := F) n) := by
  constructor
  rw [compactHaar, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self

instance (n : ℕ) : (compactHaar (F := F) n).IsHaarMeasure := by
  unfold compactHaar
  infer_instance

instance (n : ℕ) : (compactHaar (F := F) n).IsMulRightInvariant := by
  constructor
  intro g
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

variable [MeasurableSpace F] [BorelSpace F]

/-- The image of `μT^n ⊗ μ^{n(n-1)/2} ⊗ (Haar probability on K)` under the Borel coordinates
`diag(d) n(x) k`. For a σ-finite Haar measure `μT` on `Fˣ` and an additive Haar measure `μ` on
`F` it is a Haar measure on `GL_n(F)` (the instance below). -/
def borelHaar (μT : Measure Fˣ) (μ : Measure F) (n : ℕ) : Measure (Langlands.GeneralLinear n F) :=
  ((Measure.pi fun _ : Fin n => μT).prod
    ((Measure.pi fun _ : (singletons n).RadicalPatternEntries (fun _ => True) => μ).prod
      (compactHaar n))).map (borelPoint n)

instance (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT] (μ : Measure F)
    [μ.IsAddHaarMeasure] (n : ℕ) : (borelHaar μT μ n).IsHaarMeasure := by
  obtain ⟨c, hc, he⟩ := exists_haar_eq_map_borel n (Measure.haar)
    (Measure.pi fun _ : Fin n => μT) μ (compactHaar n)
  have : borelHaar μT μ n = c⁻¹ • (Measure.haar : Measure (Langlands.GeneralLinear n F)) := by
    rw [he, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rfl
  rw [this]
  exact IsHaarMeasure.nnreal_smul _ (inv_ne_zero hc.ne')

variable {N : ℕ}

/-- **Haar integrals on a block Levi subgroup in Borel coordinates**, for the product of the
normalized measures `borelHaar` of the blocks. -/
theorem lintegral_pi_borelHaar (A : BlockShape N) (μT : Measure Fˣ) [μT.IsHaarMeasure]
    [SigmaFinite μT] (μ : Measure F) [μ.IsAddHaarMeasure] (h : A.Levi F → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ m, h m ∂(Measure.pi fun i => borelHaar μT μ (A.size i)) = ∫⁻ d, ∫⁻ z, ∫⁻ j,
      h (fun i => borelPoint (A.size i) (blockDiagonalCoordinates A d i, fun q => z ⟨i, q⟩, j i))
        ∂(Measure.pi fun i => compactHaar (A.size i))
        ∂(Measure.pi fun _ : BlockUnipotentEntries A => μ) ∂(Measure.pi fun _ : Fin N => μT) := by
  let ν : ∀ i, Measure ((Fin (A.size i) → Fˣ) ×
      (((singletons (A.size i)).RadicalPatternEntries (fun _ => True) → F) ×
        unitaryCompact F (A.size i))) := fun i =>
    (Measure.pi fun _ : Fin (A.size i) => μT).prod
      ((Measure.pi fun _ : (singletons (A.size i)).RadicalPatternEntries (fun _ => True) => μ).prod
        (compactHaar (A.size i)))
  let Φ : ((i : Fin A.length) → (Fin (A.size i) → Fˣ) ×
      (((singletons (A.size i)).RadicalPatternEntries (fun _ => True) → F) ×
        unitaryCompact F (A.size i))) → A.Levi F :=
    fun p i => borelPoint (A.size i) (p i)
  have hΦ : Measurable Φ := Measurable.of_eval (f := Φ) fun i =>
    (continuous_borelPoint (F := F) _).measurable.comp (measurable_pi_apply i)
  have hpi : Measure.pi (fun i => borelHaar μT μ (A.size i)) = (Measure.pi ν).map Φ := by
    refine Measure.pi_eq fun s hs => ?_
    have hpre : Φ ⁻¹' Set.univ.pi s = Set.univ.pi fun i => borelPoint (A.size i) ⁻¹' s i := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      rfl
    rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [borelHaar, Measure.map_apply (continuous_borelPoint _).measurable (hs i)]
  have hL := measurePreserving_leviCoordinates A μT μ (fun i => compactHaar (A.size i))
  have hhΦ : Measurable fun p => h (Φ p) := hh.comp hΦ
  have hG : Measurable fun q => h (Φ (leviCoordinates A q)) :=
    hhΦ.comp (leviCoordinates A).measurable
  rw [hpi, lintegral_map hh hΦ,
    ← hL.lintegral_comp_emb (leviCoordinates A).measurableEmbedding, lintegral_prod _ hG.aemeasurable]
  have key : ∀ d : Fin N → Fˣ,
      ∫⁻ y, h (Φ (leviCoordinates A (d, y)))
          ∂((Measure.pi fun _ : BlockUnipotentEntries A => μ).prod
            (Measure.pi fun i => compactHaar (A.size i))) =
        ∫⁻ z, ∫⁻ j,
          h (fun i => borelPoint (A.size i) (blockDiagonalCoordinates A d i, fun q => z ⟨i, q⟩, j i))
          ∂(Measure.pi fun i => compactHaar (A.size i))
          ∂(Measure.pi fun _ : BlockUnipotentEntries A => μ) := by
    intro d
    have hy : Measurable fun y : (BlockUnipotentEntries A → F) ×
        ((i : Fin A.length) → unitaryCompact F (A.size i)) =>
        h (Φ (leviCoordinates A (d, y))) :=
      have h0 := hG.comp (measurable_prodMk_left (x := d))
      h0
    exact lintegral_prod _ hy.aemeasurable
  simp only [key]

omit [MeasurableSpace F] [BorelSpace F] in
/-- Conjugation by a unitary block-diagonal element does not scale the radical blocks. -/
theorem orderedBlockScale_of_unitary (A : BlockShape N) (m : A.Levi F)
    (hm : ∀ i, m i ∈ unitaryCompact F (A.size i)) (i j : Fin A.length) :
    orderedBlockScale A m i j = 1 := by
  have hdet : ∀ i, ‖((m i : Langlands.GeneralLinear (A.size i) F) :
      Matrix (Fin (A.size i)) (Fin (A.size i)) F).det‖ = 1 :=
    fun i => CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (hm i))
  simp [orderedBlockScale, hdet]

omit [MeasurableSpace F] [BorelSpace F] in
/-- Left translation by a block-diagonal compact element preserves the Haar probability measure
on `K`. -/
theorem lintegral_leviCompact_mul (A : BlockShape N)
    (j : (i : Fin A.length) → unitaryCompact F (A.size i))
    (φ : Langlands.GeneralLinear N F → ℝ≥0∞) :
    ∫⁻ k, φ (A.leviEmbedding F (fun i => (j i).val) * k.val) ∂(compactHaar N) =
      ∫⁻ k, φ k.val ∂(compactHaar N) :=
  lintegral_mul_left_eq_self (μ := compactHaar (F := F) N) (fun k => φ k.val)
    (Langlands.Global.ArchimedeanCompactBlocks.compactLeviEmbedding F A j)

/-- Conjugation by a block-diagonal compact element preserves the radical coordinate measure. -/
theorem lintegral_leviCompact_conj_radical (A : BlockShape N) (μ : Measure F) [μ.IsAddHaarMeasure]
    (j : (i : Fin A.length) → unitaryCompact F (A.size i))
    (φ : Langlands.GeneralLinear N F → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ u, φ (A.leviEmbedding F (fun i => (j i).val) * scalarRadicalPattern A (fun _ => True) u *
        (A.leviEmbedding F (fun i => (j i).val))⁻¹)
        ∂(Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ) =
      ∫⁻ u, φ (scalarRadicalPattern A (fun _ => True) u)
        ∂(Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ) := by
  have hL : 1 * (A.leviEmbedding F (fun i => (j i).val))⁻¹ * 1⁻¹ =
      A.leviEmbedding F (fun i => ((j i).val)⁻¹) := by
    rw [one_mul, inv_one, mul_one, ← map_inv]
    rfl
  have h := lintegral_conjPatternPoint A (fun _ => True) μ 1
    (A.leviEmbedding F (fun i => (j i).val))⁻¹ (fun i => ((j i).val)⁻¹) hL φ hφ
  rw [Finset.prod_eq_one (fun ij _ => orderedBlockScale_of_unitary A _
    (fun i => inv_mem (j i).property) _ _), ENNReal.coe_one, one_mul] at h
  simpa only [inv_inv, inv_one, one_mul, mul_one] using h

/-- **Haar measure of `GL_N(F)` in parabolic Iwasawa coordinates.** For a Haar measure `μG`,
`∫_G f = c ∫_M ∫_U ∫_K f(m u k)` for every block shape, with the product of the normalized
measures `borelHaar` on the Levi factor, the product measure on the radical entries, and the
Haar probability measure on `K`. The constant does not depend on the shape. -/
theorem exists_lintegral_parabolic (μG : Measure (Langlands.GeneralLinear N F)) [μG.IsHaarMeasure]
    (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT] (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (A : BlockShape N) (f : Langlands.GeneralLinear N F → ℝ≥0∞),
      Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ m, ∫⁻ u, ∫⁻ k,
        f (A.leviEmbedding F m * scalarRadicalPattern A (fun _ => True) u * k.val)
        ∂(compactHaar N) ∂(Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)
        ∂(Measure.pi fun i => borelHaar μT μ (A.size i)) := by
  obtain ⟨c, hc, hB⟩ := exists_lintegral_eq_borel_blocks μG (Measure.pi fun _ : Fin N => μT) μ
    (compactHaar N)
  refine ⟨c, hc, fun A f hf => ?_⟩
  let β : (Fin N → Fˣ) × (BlockUnipotentEntries A → F) → Langlands.GeneralLinear N F :=
    fun x => diagonalMatrixUnits F x.1 * A.leviEmbedding F (blockUnipotent A x.2)
  let lK : ((i : Fin A.length) → unitaryCompact F (A.size i)) → Langlands.GeneralLinear N F :=
    fun j => A.leviEmbedding F (fun i => (j i).val)
  have hcontZ : Continuous fun z : BlockUnipotentEntries A → F =>
      A.leviEmbedding F (blockUnipotent A z) := by
    refine (A.leviEmbeddingContinuous F).continuous.comp (continuous_pi fun i => ?_)
    exact (continuous_scalarRadicalPattern (singletons (A.size i)) (fun _ => True)).comp
      (continuous_pi fun q => continuous_apply _)
  have hβ : Measurable β :=
    (((continuous_diagonalMatrixUnits N).comp continuous_fst).mul
      (hcontZ.comp continuous_snd)).measurable
  have hυ : Measurable (scalarRadicalPattern (F := F) A (fun _ => True)) :=
    (continuous_scalarRadicalPattern A (fun _ => True)).measurable
  have hι : Measurable (A.leviEmbedding F) := (A.leviEmbeddingContinuous F).continuous.measurable
  have hκ : Measurable (Subtype.val : unitaryCompact F N → Langlands.GeneralLinear N F) :=
    measurable_subtype_coe
  have hl : Measurable lK := hι.comp (Measurable.of_eval
    (f := fun j : (i : Fin A.length) → unitaryCompact F (A.size i) => fun i => (j i).val)
    fun i => measurable_subtype_coe.comp (measurable_pi_apply i))
  have hB' : ∀ f : Langlands.GeneralLinear N F → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = (c : ℝ≥0∞) * ∫⁻ x, ∫⁻ u, ∫⁻ k,
        f (β x * scalarRadicalPattern A (fun _ => True) u * k.val) ∂(compactHaar N)
        ∂(Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)
        ∂((Measure.pi fun _ : Fin N => μT).prod
          (Measure.pi fun _ : BlockUnipotentEntries A => μ)) := by
    intro f hf
    have h3 : Measurable fun q : (((Fin N → Fˣ) × (BlockUnipotentEntries A → F)) ×
        (A.RadicalPatternEntries (fun _ => True) → F)) × unitaryCompact F N =>
        f (β q.1.1 * scalarRadicalPattern A (fun _ => True) q.1.2 * q.2.val) :=
      hf.comp (((hβ.comp (measurable_fst.comp measurable_fst)).mul
        (hυ.comp (measurable_snd.comp measurable_fst))).mul (hκ.comp measurable_snd))
    have h2 : Measurable fun q : ((Fin N → Fˣ) × (BlockUnipotentEntries A → F)) ×
        (A.RadicalPatternEntries (fun _ => True) → F) =>
        ∫⁻ k, f (β q.1 * scalarRadicalPattern A (fun _ => True) q.2 * k.val) ∂(compactHaar N) :=
      have h0 := h3.lintegral_prod_right' (ν := compactHaar N)
      h0
    have h1 : Measurable fun x : (Fin N → Fˣ) × (BlockUnipotentEntries A → F) =>
        ∫⁻ u, ∫⁻ k, f (β x * scalarRadicalPattern A (fun _ => True) u * k.val) ∂(compactHaar N)
          ∂(Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ) :=
      have h0 := h2.lintegral_prod_right'
        (ν := Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)
      h0
    rw [hB A f hf, lintegral_prod _ h1.aemeasurable]
  have hM : ∀ h : Langlands.GeneralLinear N F → ℝ≥0∞, Measurable h →
      ∫⁻ m, h (A.leviEmbedding F m) ∂(Measure.pi fun i => borelHaar μT μ (A.size i)) =
        1 * ∫⁻ x, ∫⁻ j, h (β x * lK j) ∂(Measure.pi fun i => compactHaar (A.size i))
          ∂((Measure.pi fun _ : Fin N => μT).prod
            (Measure.pi fun _ : BlockUnipotentEntries A => μ)) := by
    intro h hh
    have hhι : Measurable fun m : A.Levi F => h (A.leviEmbedding F m) := hh.comp hι
    rw [lintegral_pi_borelHaar A μT μ _ hhι, one_mul]
    have hpt : ∀ d z j, A.leviEmbedding F (fun i => borelPoint (A.size i)
        (blockDiagonalCoordinates A d i, fun q => z ⟨i, q⟩, j i)) = β (d, z) * lK j := by
      intro d z j
      have e : (fun i => borelPoint (A.size i)
          (blockDiagonalCoordinates A d i, fun q => z ⟨i, q⟩, j i)) =
          (fun i => diagonalMatrixUnits F (blockDiagonalCoordinates A d i)) * blockUnipotent A z *
            (fun i => (j i).val) := rfl
      rw [e, map_mul, map_mul, leviEmbedding_blockDiagonal]
    have hmeas : Measurable fun x : (Fin N → Fˣ) × (BlockUnipotentEntries A → F) =>
        ∫⁻ j, h (β x * lK j) ∂(Measure.pi fun i => compactHaar (A.size i)) := by
      have h2 : Measurable fun q : ((Fin N → Fˣ) × (BlockUnipotentEntries A → F)) ×
          ((i : Fin A.length) → unitaryCompact F (A.size i)) => h (β q.1 * lK q.2) :=
        hh.comp ((hβ.comp measurable_fst).mul (hl.comp measurable_snd))
      have h0 := h2.lintegral_prod_right' (ν := Measure.pi fun i => compactHaar (A.size i))
      exact h0
    rw [lintegral_prod _ hmeas.aemeasurable]
    simp only [hpt]
  have hstage := Langlands.Archimedean.StageIwasawa.lintegral_levi_stage hβ hυ hι hκ hl
    (μG := μG) (μU := Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)
    (ν := compactHaar N) (νM := Measure.pi fun i => compactHaar (A.size i)) hB' hM
    (fun j φ hφ => lintegral_leviCompact_conj_radical A μ j φ hφ)
    (fun j φ _ => lintegral_leviCompact_mul A j φ) f hf
  rw [one_mul] at hstage
  exact hstage

end Langlands.NormalizedIntertwining.Archimedean
