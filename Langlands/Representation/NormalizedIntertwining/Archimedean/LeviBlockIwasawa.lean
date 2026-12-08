import Langlands.Representation.NormalizedIntertwining.Archimedean.BorelBlockIwasawa

/-! # Haar measure of a block Levi subgroup in Borel coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean Langlands.GroupScheme.GeneralLinear
open scoped ENNReal NNReal

variable {F : Type} [RCLike F]

local instance glBorelMeasurable' {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpace' {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance unitsBorelMeasurable' : MeasurableSpace (Fˣ) := borel _
local instance unitsBorelSpace' : BorelSpace (Fˣ) := ⟨rfl⟩
local instance unitsSecondCountable' : SecondCountableTopology (Fˣ) :=
  (show Topology.IsEmbedding (Units.val : Fˣ → F) from
    Units.isEmbedding_val₀).isInducing.secondCountableTopology
local instance matrixSecondCountable' {n : ℕ} : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance glSecondCountable' {n : ℕ} : SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology

/-- For the shape with blocks of size one, the block-diagonal unitriangular part is trivial. -/
theorem leviEmbedding_blockUnipotent_singletons {n : ℕ}
    (z : BlockUnipotentEntries (singletons n) → F) :
    (singletons n).leviEmbedding F (blockUnipotent (singletons n) z) = 1 := by
  have h1 : ∀ i, blockUnipotent (singletons n) z i = 1 := by
    intro i
    apply Units.ext
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    change (scalarRadicalPattern (singletons ((singletons n).size i)) (fun _ => True)
      (fun q => z ⟨i, q⟩) : Langlands.GeneralLinear _ F) 0 0 = (1 : Langlands.GeneralLinear _ F) 0 0
    rw [singleton_scalarRadicalPattern_apply, dite_eq_right (fun h => lt_irrefl _ h.1)]
    simp
  have : blockUnipotent (singletons n) z = 1 := funext h1
  rw [this, map_one]


instance (n : ℕ) : IsEmpty (BlockUnipotentEntries (singletons n)) := by
  constructor
  rintro ⟨i, ⟨⟨⟨⟨a, b⟩, h⟩, _⟩, _⟩⟩
  have : a = b := Subsingleton.elim _ _
  subst this
  exact lt_irrefl _ h

theorem continuous_diagonalMatrixUnits (n : ℕ) :
    Continuous (diagonalMatrixUnits F : (Fin n → Fˣ) → Langlands.GeneralLinear n F) := by
  apply Units.continuous_iff.2
  constructor
  · change Continuous fun d : Fin n → Fˣ => Matrix.diagonal fun i => (d i : F)
    exact (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_diagonal
  · change Continuous fun d : Fin n → Fˣ => ((diagonalMatrixUnits F d)⁻¹ : Langlands.GeneralLinear n F).val
    simp only [← map_inv]
    change Continuous fun d : Fin n → Fˣ => Matrix.diagonal fun i => (((d i)⁻¹ : Fˣ) : F)
    exact (continuous_pi fun i => Units.continuous_val.comp
      (continuous_inv.comp (continuous_apply (A := fun _ : Fin n => Fˣ) i))).matrix_diagonal

/-- Borel coordinates `(d, x, k) ↦ diag(d) n(x) k` on `GL_n(F)`, with `n(x)` the upper
unitriangular matrix with entries `x`. -/
def borelPoint (n : ℕ) (p : (Fin n → Fˣ) × (((singletons n).RadicalPatternEntries
    (fun _ => True) → F) × unitaryCompact F n)) : Langlands.GeneralLinear n F :=
  diagonalMatrixUnits F p.1 * scalarRadicalPattern (singletons n) (fun _ => True) p.2.1 * p.2.2.val

theorem continuous_borelPoint (n : ℕ) : Continuous (borelPoint (F := F) n) :=
  (((continuous_diagonalMatrixUnits n).comp continuous_fst).mul
    ((continuous_scalarRadicalPattern (singletons n) (fun _ => True)).comp
      (continuous_fst.comp continuous_snd))).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

/-! ### Regrouping product measures -/

section Regroup

open MeasurableSpace Set

variable {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, MeasurableSpace (β i)]

variable (α β) in
/-- Dependent version of `MeasurableEquiv.arrowProdEquivProdArrow`. -/
def piProdEquiv : ((i : ι) → α i × β i) ≃ᵐ ((i : ι) → α i) × ((i : ι) → β i) where
  toEquiv := Equiv.arrowProdEquivProdArrow ι α β
  measurable_toFun :=
    (Measurable.of_eval (f := fun f : (i : ι) → α i × β i => fun i => (f i).1)
      fun i => (measurable_pi_apply i).fst).prodMk
    (Measurable.of_eval (f := fun f : (i : ι) → α i × β i => fun i => (f i).2)
      fun i => (measurable_pi_apply i).snd)
  measurable_invFun :=
    Measurable.of_eval (f := fun p : ((i : ι) → α i) × ((i : ι) → β i) => fun i => (p.1 i, p.2 i))
      fun i => ((measurable_pi_apply i).comp (measurable_fst (α := (i : ι) → α i)
          (β := (i : ι) → β i))).prodMk
        ((measurable_pi_apply i).comp (measurable_snd (α := (i : ι) → α i) (β := (i : ι) → β i)))

omit [Fintype ι] in
theorem piProdEquiv_apply (x : (i : ι) → α i × β i) :
    piProdEquiv α β x = (fun i => (x i).1, fun i => (x i).2) := rfl

theorem measurePreserving_piProdEquiv (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (piProdEquiv α β) (Measure.pi fun i => (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) where
  measurable := (piProdEquiv α β).measurable
  map_eq := by
    refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi (fun i ↦ (ν i).toFiniteSpanningSetsIn))) ?_).symm
    · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
      · exact (FiniteSpanningSetsIn.pi (fun i ↦ (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
      · exact (FiniteSpanningSetsIn.pi (fun i ↦ (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
    · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
      rw [MeasurableEquiv.map_apply]
      rw [show (piProdEquiv α β) ⁻¹' (univ.pi s ×ˢ univ.pi t) =
          (univ.pi fun i ↦ s i ×ˢ t i) by
          ext x
          simp only [Set.mem_preimage, piProdEquiv_apply, Set.mem_prod, Set.mem_pi, Set.mem_univ,
            true_implies]
          exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩]
      simp_rw [pi_pi, prod_prod, pi_pi, Finset.prod_mul_distrib]

/-- Uncurrying a product of product measures over a sigma type. -/
theorem measurePreserving_piCurry_symm {K : ι → Type*} [∀ i, Fintype (K i)]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : K i) => X)).symm
      (Measure.pi fun i => Measure.pi fun _ : K i => μ)
      (Measure.pi fun _ : Σ i, K i => μ) := by
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : K i) => X)
  let μ₀ := Measure.pi fun i => Measure.pi fun _ : K i => μ
  refine ⟨e.symm.measurable, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  change (Measure.map e.symm μ₀) (Set.univ.pi s) = _
  rw [e.symm.map_apply (μ := μ₀) (Set.univ.pi s)]
  have he : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi fun j => s ⟨i, j⟩) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h q => h q.1 q.2⟩
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

end Regroup

/-! ### Diagonal coordinates block by block -/

variable {N : ℕ}

/-- Diagonal coordinates read block by block. -/
def blockDiagonalCoordinates (A : BlockShape N) :
    (Fin N → Fˣ) ≃ᵐ ((i : Fin A.length) → Fin (A.size i) → Fˣ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Fˣ) A.indexEquiv).symm.trans
    (MeasurableEquiv.piCurry fun (i : Fin A.length) (_ : Fin (A.size i)) => Fˣ)

theorem blockDiagonalCoordinates_apply (A : BlockShape N) (d : Fin N → Fˣ) (i : Fin A.length)
    (a : Fin (A.size i)) : blockDiagonalCoordinates A d i a = d (A.index i a) := rfl

theorem measurePreserving_blockDiagonalCoordinates (A : BlockShape N) (μT : Measure Fˣ)
    [SigmaFinite μT] :
    MeasurePreserving (blockDiagonalCoordinates A) (Measure.pi fun _ : Fin N => μT)
      (Measure.pi fun i => Measure.pi fun _ : Fin (A.size i) => μT) :=
  ((measurePreserving_piCurry_symm (K := fun i : Fin A.length => Fin (A.size i)) μT).symm _).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin N => μT) A.indexEquiv).symm _)

/-- The block-diagonal embedding of diagonal matrices is diagonal. -/
theorem leviEmbedding_blockDiagonal (A : BlockShape N) (d : Fin N → Fˣ) :
    A.leviEmbedding F (fun i => diagonalMatrixUnits F (blockDiagonalCoordinates A d i)) =
      diagonalMatrixUnits F d := by
  apply Units.ext
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := A.indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := A.indexEquiv.surjective q
  change (A.leviEmbedding F _ : Matrix (Fin N) (Fin N) F) (A.index i a) (A.index j b) =
    (diagonalMatrixUnits F d : Matrix (Fin N) (Fin N) F) (A.index i a) (A.index j b)
  by_cases hij : i = j
  · subst hij
    rw [leviEmbedding_apply_same]
    simp only [diagonalMatrixUnits_val, Matrix.diagonal_apply, blockDiagonalCoordinates_apply,
      (A.index i).injective.eq_iff]
  · rw [leviEmbedding_apply_ne A F _ a b hij, diagonalMatrixUnits_val, Matrix.diagonal_apply,
      ite_eq_right_iff.mpr]
    intro h
    exact (hij (Sigma.mk.inj_iff.mp (A.indexEquiv.injective h)).1).elim

variable [MeasurableSpace F] [BorelSpace F]

/-- **Haar integrals on `GL_n(F)` in Borel coordinates.** -/
theorem exists_lintegral_eq_borel (n : ℕ) (μG : Measure (Langlands.GeneralLinear n F))
    [μG.IsHaarMeasure] (μD : Measure (Fin n → Fˣ)) [μD.IsHaarMeasure] [SFinite μD]
    (μ : Measure F) [μ.IsAddHaarMeasure] (μK : Measure (unitaryCompact F n)) [μK.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : Langlands.GeneralLinear n F → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ d, ∫⁻ x, ∫⁻ k,
        f (diagonalMatrixUnits F d * scalarRadicalPattern (singletons n) (fun _ => True) x * k.val)
          ∂μK ∂(Measure.pi fun _ : (singletons n).RadicalPatternEntries (fun _ => True) => μ)
          ∂μD := by
  obtain ⟨c, hc, h⟩ := exists_lintegral_eq_borel_blocks μG μD μ μK
  refine ⟨c, hc, fun f hf => ?_⟩
  rw [h (singletons n) f hf]
  congr 1
  refine lintegral_congr fun d => ?_
  simp only [leviEmbedding_blockUnipotent_singletons, mul_one]
  rw [lintegral_const, Measure.pi_of_empty (fun _ : BlockUnipotentEntries (singletons n) => μ),
    measure_univ, mul_one]

/-- **Haar measure of `GL_n(F)` in Borel coordinates.** -/
theorem exists_haar_eq_map_borel (n : ℕ) (μG : Measure (Langlands.GeneralLinear n F))
    [μG.IsHaarMeasure] (μD : Measure (Fin n → Fˣ)) [μD.IsHaarMeasure] [SFinite μD]
    (μ : Measure F) [μ.IsAddHaarMeasure] (μK : Measure (unitaryCompact F n)) [μK.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μG = c • (μD.prod
      ((Measure.pi fun _ : (singletons n).RadicalPatternEntries (fun _ => True) => μ).prod μK)).map
        (borelPoint n) := by
  obtain ⟨c, hc, h⟩ := exists_lintegral_eq_borel n μG μD μ μK
  have : SecondCountableTopology (unitaryCompact F n) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : CompactSpace (unitaryCompact F n) :=
    isCompact_iff_compactSpace.mp (Stages.isCompact_unitaryCompact' n)
  refine ⟨c, hc, ?_⟩
  have hm := (continuous_borelPoint (F := F) n).measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfm : Measurable fun p => f (borelPoint n p) := hf.comp hm
  rw [h f hf, lintegral_smul_measure, lintegral_map hf hm, ENNReal.smul_def, smul_eq_mul,
    lintegral_prod _ hfm.aemeasurable]
  have key : ∀ d : Fin n → Fˣ,
      ∫⁻ x, ∫⁻ k : unitaryCompact F n, f (diagonalMatrixUnits F d *
          scalarRadicalPattern (singletons n) (fun _ => True) x * k.val) ∂μK
          ∂(Measure.pi fun _ : (singletons n).RadicalPatternEntries (fun _ => True) => μ) =
        ∫⁻ y, f (borelPoint n (d, y))
          ∂((Measure.pi fun _ : (singletons n).RadicalPatternEntries (fun _ => True) => μ).prod
            μK) := by
    intro d
    have hy : Measurable fun y : ((singletons n).RadicalPatternEntries (fun _ => True) → F) ×
        unitaryCompact F n => f (borelPoint n (d, y)) :=
      have h0 := hfm.comp (measurable_prodMk_left (x := d))
      h0
    exact (lintegral_prod _ hy.aemeasurable).symm
  simp only [key]

/-! ### The Levi product -/

/-- Coordinates of the Levi product: diagonal entries, unipotent entries of each block, and a
compact element in each block. -/
def leviCoordinates (A : BlockShape N) :
    (Fin N → Fˣ) × ((BlockUnipotentEntries A → F) ×
      ((i : Fin A.length) → unitaryCompact F (A.size i))) ≃ᵐ
      ((i : Fin A.length) → (Fin (A.size i) → Fˣ) ×
        (((singletons (A.size i)).RadicalPatternEntries (fun _ => True) → F) ×
          unitaryCompact F (A.size i))) :=
  ((blockDiagonalCoordinates A).prodCongr
    ((MeasurableEquiv.piCurry fun (i : Fin A.length)
      (_ : (singletons (A.size i)).RadicalPatternEntries (fun _ => True)) => F).prodCongr
      (MeasurableEquiv.refl _))).trans
    (((MeasurableEquiv.refl _).prodCongr (piProdEquiv _ _).symm).trans (piProdEquiv _ _).symm)

omit [BorelSpace F] in
theorem leviCoordinates_apply (A : BlockShape N) (d : Fin N → Fˣ)
    (z : BlockUnipotentEntries A → F) (j : (i : Fin A.length) → unitaryCompact F (A.size i))
    (i : Fin A.length) :
    leviCoordinates A (d, z, j) i = (blockDiagonalCoordinates A d i, fun q => z ⟨i, q⟩, j i) :=
  rfl

omit [BorelSpace F] in
theorem measurePreserving_leviCoordinates (A : BlockShape N) (μT : Measure Fˣ) [SigmaFinite μT]
    (μ : Measure F) [SigmaFinite μ] (νK : ∀ i, Measure (unitaryCompact F (A.size i)))
    [∀ i, SigmaFinite (νK i)] :
    MeasurePreserving (leviCoordinates A)
      ((Measure.pi fun _ : Fin N => μT).prod
        ((Measure.pi fun _ : BlockUnipotentEntries A => μ).prod (Measure.pi νK)))
      (Measure.pi fun i => (Measure.pi fun _ : Fin (A.size i) => μT).prod
        ((Measure.pi fun _ : (singletons (A.size i)).RadicalPatternEntries (fun _ => True) => μ).prod
          (νK i))) := by
  have h1 := (measurePreserving_blockDiagonalCoordinates A μT).prod
    (((measurePreserving_piCurry_symm
      (K := fun i : Fin A.length => (singletons (A.size i)).RadicalPatternEntries (fun _ => True))
      μ).symm _).prod (MeasurePreserving.id (Measure.pi νK)))
  have h2 := (MeasurePreserving.id (Measure.pi fun i => Measure.pi fun _ : Fin (A.size i) => μT)).prod
    ((measurePreserving_piProdEquiv (fun i => Measure.pi fun _ :
      (singletons (A.size i)).RadicalPatternEntries (fun _ => True) => μ) νK).symm _)
  have h3 := (measurePreserving_piProdEquiv (fun i => Measure.pi fun _ : Fin (A.size i) => μT)
    (fun i => (Measure.pi fun _ :
      (singletons (A.size i)).RadicalPatternEntries (fun _ => True) => μ).prod (νK i))).symm _
  exact h3.comp (h2.comp h1)

/-- **Haar integrals on a block Levi subgroup in Borel coordinates.** For Haar measures `μM i`
on the blocks `GL_{n_i}(F)`, the product measure is a positive multiple of the image of the
product of the Borel coordinate measures of the blocks. -/
theorem exists_lintegral_levi_eq (A : BlockShape N)
    (μM : ∀ i, Measure (Langlands.GeneralLinear (A.size i) F)) [∀ i, (μM i).IsHaarMeasure]
    [∀ i, SigmaFinite (μM i)]
    (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT] (μ : Measure F) [μ.IsAddHaarMeasure]
    (νK : ∀ i, Measure (unitaryCompact F (A.size i))) [∀ i, (νK i).IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ h : A.Levi F → ℝ≥0∞, Measurable h →
      ∫⁻ m, h m ∂(Measure.pi μM) = c * ∫⁻ d, ∫⁻ z, ∫⁻ j,
        h (fun i => borelPoint (A.size i) (blockDiagonalCoordinates A d i, fun q => z ⟨i, q⟩, j i))
          ∂(Measure.pi νK) ∂(Measure.pi fun _ : BlockUnipotentEntries A => μ)
          ∂(Measure.pi fun _ : Fin N => μT) := by
  have hcpt : ∀ i, CompactSpace (unitaryCompact F (A.size i)) := fun i =>
    isCompact_iff_compactSpace.mp (Stages.isCompact_unitaryCompact' _)
  have hblk := fun i => exists_haar_eq_map_borel (A.size i) (μM i)
    (Measure.pi fun _ : Fin (A.size i) => μT) μ (νK i)
  choose c hc he using hblk
  refine ⟨∏ i, c i, Finset.prod_pos fun i _ => hc i, fun h hh => ?_⟩
  let ν : ∀ i, Measure ((Fin (A.size i) → Fˣ) ×
      (((singletons (A.size i)).RadicalPatternEntries (fun _ => True) → F) ×
        unitaryCompact F (A.size i))) := fun i =>
    (Measure.pi fun _ : Fin (A.size i) => μT).prod
      ((Measure.pi fun _ : (singletons (A.size i)).RadicalPatternEntries (fun _ => True) => μ).prod
        (νK i))
  let Φ : ((i : Fin A.length) → (Fin (A.size i) → Fˣ) ×
      (((singletons (A.size i)).RadicalPatternEntries (fun _ => True) → F) ×
        unitaryCompact F (A.size i))) → A.Levi F :=
    fun p i => borelPoint (A.size i) (p i)
  have hΦ : Measurable Φ := Measurable.of_eval (f := Φ) fun i =>
    (continuous_borelPoint (F := F) _).measurable.comp (measurable_pi_apply i)
  have hpi : Measure.pi μM = ((∏ i, c i : ℝ≥0) : ℝ≥0∞) • (Measure.pi ν).map Φ := by
    refine Measure.pi_eq fun s hs => ?_
    have hpre : Φ ⁻¹' Set.univ.pi s = Set.univ.pi fun i => borelPoint (A.size i) ⁻¹' s i := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      rfl
    rw [Measure.smul_apply, Measure.map_apply hΦ (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi,
      smul_eq_mul, ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [he i, Measure.smul_apply, Measure.map_apply (continuous_borelPoint _).measurable (hs i),
      ENNReal.smul_def, smul_eq_mul]
  have hL := measurePreserving_leviCoordinates A μT μ νK
  have hhΦ : Measurable fun p => h (Φ p) := hh.comp hΦ
  have hG : Measurable fun q => h (Φ (leviCoordinates A q)) :=
    hhΦ.comp (leviCoordinates A).measurable
  rw [hpi, lintegral_smul_measure, lintegral_map hh hΦ,
    ← hL.lintegral_comp_emb (leviCoordinates A).measurableEmbedding, lintegral_prod _ hG.aemeasurable]
  have key : ∀ d : Fin N → Fˣ,
      ∫⁻ y, h (Φ (leviCoordinates A (d, y)))
          ∂((Measure.pi fun _ : BlockUnipotentEntries A => μ).prod (Measure.pi νK)) =
        ∫⁻ z, ∫⁻ j,
          h (fun i => borelPoint (A.size i) (blockDiagonalCoordinates A d i, fun q => z ⟨i, q⟩, j i))
          ∂(Measure.pi νK) ∂(Measure.pi fun _ : BlockUnipotentEntries A => μ) := by
    intro d
    have hy : Measurable fun y : (BlockUnipotentEntries A → F) ×
        ((i : Fin A.length) → unitaryCompact F (A.size i)) =>
        h (Φ (leviCoordinates A (d, y))) :=
      have h0 := hG.comp (measurable_prodMk_left (x := d))
      h0
    exact lintegral_prod _ hy.aemeasurable
  simp only [key]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
