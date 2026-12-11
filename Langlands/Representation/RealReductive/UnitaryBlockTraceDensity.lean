import Langlands.Representation.RealReductive.UnitaryBlockOrbitalProducts
import Langlands.Representation.RealReductive.UnitaryLieFactorTraceDensity

/-! # The trace scale of Haar measure in unitary block coordinates -/

noncomputable section

open Filter Langlands.LinearLieGroup Langlands.Shimura Matrix MeasureTheory MeasureTheory.Measure
  Module Set
open scoped BigOperators Classical Matrix.Norms.L2Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

open private basisBox_eq from Langlands.Representation.RealReductive.UnitaryLieFactorTraceDensity

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "B" => UnitaryBlockIndex a
local notation "k" b:max => unitaryDiagonalBlockRank a b
local notation "sig" b:max => unitaryClusterSignature (a b.1) (p b.1) b.2
local notation "M" b:max => Matrix (Fin (k b)) (Fin (k b)) ℂ
local notation "A" => UnitaryProductBlockMatrices a
local notation "L" => unitaryProductBlockLie a p
local notation "V" b:max => skewCommutant (signatureAdjoint (k b) (sig b)) (1 : M b)
local notation "U" => AlgebraInvolution.unitary (unitaryProductBlockAdjoint a p)
local notation "H" => UnitaryBlockFactor a p
local notation "eG" => unitaryProductBlockFactorEquiv a p
local notation "expModel" b:max => isExpLieAlgebra_signatureUnitary (k b) (sig b)
local notation "traceForm" b:max => LinearMap.BilinForm.restrict (matrixRealTraceForm (k b)) (V b)

private local instance (m s : ℕ) : MeasurableSpace (signatureUnitary m s) := borel _
private local instance (m s : ℕ) : BorelSpace (signatureUnitary m s) := ⟨rfl⟩
private local instance (t : B) : SecondCountableTopology (H t) :=
  secondCountableTopology_subgroup _

/-- Project the block Lie algebra onto the skew Lie algebra of each signature factor. -/
def unitaryProductBlockFactorLieEquiv : L ≃ₗ[ℝ] (∀ b : B, V b) where
  toFun X b := ⟨X.val b.1 b.2,
    congrFun (congrFun ((mem_unitaryProductBlockLie_iff a p).1 X.property) b.1) b.2,
    Commute.one_right _⟩
  invFun Y := ⟨fun i c ↦ (Y ⟨i, c⟩).val, (mem_unitaryProductBlockLie_iff a p).2
    (funext fun i ↦ funext fun c ↦ (Y ⟨i, c⟩).property.1)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl
  map_add' _ _ := funext fun _ ↦ Subtype.ext rfl
  map_smul' _ _ := funext fun _ ↦ Subtype.ext rfl

private theorem block_exp_apply (X : A) (b : B) :
    NormedSpace.exp X b.1 b.2 = NormedSpace.exp (X b.1 b.2) := by
  let e : A →ₐ[ℝ] M b :=
    (Pi.evalAlgHom ℝ (fun c ↦ M (⟨b.1, c⟩ : B)) b.2).comp
      (Pi.evalAlgHom ℝ (fun i ↦ UnitaryBlockMatrices (a i)) b.1)
  change e (NormedSpace.exp X) = NormedSpace.exp (e X)
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) e
    ((continuous_apply b.2).comp (continuous_apply b.1)) X
    ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

private def blockLieBasis {d : B → ℕ} (b : ∀ t, Basis (Fin (d t)) ℝ (V t)) :
    Basis (Σ t, Fin (d t)) ℝ L :=
  (Pi.basis b).map (unitaryProductBlockFactorLieEquiv a p).symm

private def blockExponentialBox {d : ℕ} (b : Basis (Fin d) ℝ L) (ε : ℝ) : Set U :=
  (fun u : U ↦ (u.val.val : A)) ⁻¹'
    ((fun X : L ↦ NormedSpace.exp (X.val : A)) '' {X | ∀ i, |b.repr X i| < ε})

private theorem preimage_blockExponentialBox {d : B → ℕ} (b : ∀ t, Basis (Fin (d t)) ℝ (V t))
    {D : ℕ} (e : (Σ t, Fin (d t)) ≃ Fin D) {ε : ℝ} (hε : 0 < ε) :
    (eG).symm ⁻¹' blockExponentialBox a p ((blockLieBasis a p b).reindex e) ε =
      univ.pi (fun t ↦ (expModel t).exponentialBox (b t) ε) := by
  have hcoords (X : L) :
      (∀ j, |((blockLieBasis a p b).reindex e).repr X j| < ε) ↔
        ∀ t l, |(b t).repr (unitaryProductBlockFactorLieEquiv a p X t) l| < ε := by
    simp only [blockLieBasis, Basis.repr_reindex_apply, Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, Pi.basis_repr]
    simpa only [Sigma.forall] using (e.symm.surjective.forall
      (p := fun j ↦ |(b j.1).repr (unitaryProductBlockFactorLieEquiv a p X j.1) j.2| < ε)).symm
  simp only [blockExponentialBox, IsExpLieAlgebra.exponentialBox, image_comp, basisBox_eq _ hε]
  ext u
  simp only [mem_preimage, mem_image, Set.mem_pi, mem_univ, true_implies, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, he⟩ t
    refine ⟨unitaryProductBlockFactorLieEquiv a p X t, (hcoords X).1 hX t, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change NormedSpace.exp (X.val t.1 t.2) = (u t).val.val
    rw [← block_exp_apply a X.val t, he,
      ← unitaryProductBlockFactorEquiv_matrix a p ((eG).symm u) t,
      ContinuousMulEquiv.apply_symm_apply]
  · intro hu
    choose Y hY he using hu
    let X := (unitaryProductBlockFactorLieEquiv a p).symm Y
    refine ⟨X, (hcoords X).2 ?_, ?_⟩
    · simpa only [X, LinearEquiv.apply_symm_apply] using hY
    · funext i c
      let t : B := ⟨i, c⟩
      change NormedSpace.exp X.val t.1 t.2 = ((eG).symm u).val.val t.1 t.2
      rw [block_exp_apply a X.val t,
        ← unitaryProductBlockFactorEquiv_matrix a p ((eG).symm u) t,
        ContinuousMulEquiv.apply_symm_apply]
      have h := congrArg (fun z : H t ↦ z.val.val) (he t)
      change NormedSpace.exp (Y t).val = (u t).val.val at h
      rw [← h]
      exact congrArg (fun Z : ∀ t, V t ↦ NormedSpace.exp (Z t).val)
        ((unitaryProductBlockFactorLieEquiv a p).apply_symm_apply Y)

private def blockTraceGram {J : Type*} (b : Basis J ℝ L) : Matrix J J ℝ :=
  Matrix.of fun i j ↦ ∑ τ : ι, ∑ t, (trace ((b i).val τ t * (b j).val τ t)).re

private theorem det_blockTraceGram {d : B → ℕ} (b : ∀ t, Basis (Fin (d t)) ℝ (V t)) :
    (blockTraceGram a p (blockLieBasis a p b)).det =
      ∏ t, (LinearMap.BilinForm.toMatrix (b t) (traceForm t)).det := by
  let gram (t : B) := LinearMap.BilinForm.toMatrix (b t) (traceForm t)
  have hgram : blockTraceGram a p (blockLieBasis a p b) = Matrix.blockDiagonal' gram := by
    ext ⟨i, j⟩ ⟨t, l⟩
    simp only [blockTraceGram, Matrix.of_apply, blockLieBasis, Basis.map_apply, Pi.basis_apply]
    let entry (r : B) : ℝ := (trace
      (((Pi.single i (b i j) : ∀ v, V v) r).val *
        ((Pi.single t (b t l) : ∀ v, V v) r).val)).re
    change (∑ q : ι, ∑ c, entry ⟨q, c⟩) = Matrix.blockDiagonal' gram ⟨i, j⟩ ⟨t, l⟩
    rw [← Fintype.sum_sigma entry, Finset.sum_eq_single i]
    · dsimp only [entry]
      by_cases hit : i = t
      · subst t
        rw [Matrix.blockDiagonal'_apply_eq, Pi.single_eq_same, Pi.single_eq_same]
        change _ = LinearMap.BilinForm.toMatrix (b i) (traceForm i) j l
        rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply]
        exact (matrixRealTraceForm_apply (k i) _ _).symm
      · rw [Matrix.blockDiagonal'_apply_ne gram j l hit, Pi.single_eq_of_ne hit]
        simp
    · intro r _ hri
      dsimp only [entry]
      rw [Pi.single_eq_of_ne hri]
      simp
    · simp
  let : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  rw [hgram, (Matrix.blockTriangular_blockDiagonal' gram).det_fintype]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  let e : Fin (d t) ≃ {j : Σ r, Fin (d r) // j.1 = t} :=
    { toFun := fun j ↦ ⟨⟨t, j⟩, rfl⟩
      invFun := fun j ↦ j.property ▸ j.val.2
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨r, j⟩, h⟩
        change r = t at h
        subst r
        rfl }
  have he : Matrix.reindex e.symm e.symm ((Matrix.blockDiagonal' gram).toSquareBlock
      Sigma.fst t) = gram t := by
    ext j l
    exact Matrix.blockDiagonal'_apply_eq gram t j l
  change _ = (gram t).det
  rw [← he, Matrix.det_reindex_self]

private theorem blockExponentialBox_mass {d : B → ℕ} (b : ∀ t, Basis (Fin (d t)) ℝ (V t))
    {D : ℕ} (e : (Σ t, Fin (d t)) ≃ Fin D) {ε : ℝ} (hε : 0 < ε) :
    (unitaryBlockTraceHaar a p).real (blockExponentialBox a p ((blockLieBasis a p b).reindex e) ε) =
      ∏ t, (signatureTraceHaar (k t) (sig t)).real ((expModel t).exponentialBox (b t) ε) := by
  let e' := (eG).symm.toHomeomorph.toMeasurableEquiv
  simp only [measureReal_def]
  change ((Measure.pi (fun t ↦ signatureTraceHaar (k t) (sig t))).map e'
    (blockExponentialBox a p ((blockLieBasis a p b).reindex e) ε)).toReal = _
  rw [e'.map_apply]
  change (Measure.pi (fun t ↦ signatureTraceHaar (k t) (sig t))
    ((eG).symm ⁻¹' blockExponentialBox a p ((blockLieBasis a p b).reindex e) ε)).toReal = _
  rw [preimage_blockExponentialBox a p b e hε, Measure.pi_pi, ENNReal.toReal_prod]

/-- Haar measure of trace scale `c` is `c` times the product of the
trace-normalized signature measures. -/
theorem eq_smul_unitaryBlockTraceHaar_of_density (μ : Measure U) [μ.IsHaarMeasure]
    {c : ℝ} (hc : 0 < c) (hμ : HasUnitaryProductBlockTraceDensity a p μ c) :
    μ = c.toNNReal • unitaryBlockTraceHaar a p := by
  let (t : B) : LocallyCompactSpace (H t) := (expModel t).locallyCompactSpace
  let : LocallyCompactSpace U := (eG).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : SecondCountableTopology U := secondCountableTopology_subgroup _
  let q := haarScalarFactor μ (unitaryBlockTraceHaar a p)
  have hq : μ = q • unitaryBlockTraceHaar a p := isMulLeftInvariant_eq_smul _ _
  let d (t : B) := finrank ℝ (V t)
  let b (t : B) : Basis (Fin (d t)) ℝ (V t) := Module.finBasis ℝ (V t)
  let e := Fintype.equivFin (Σ t, Fin (d t))
  let b' := (blockLieBasis a p b).reindex e
  have hd : Fintype.card (Σ t, Fin (d t)) = ∑ t, d t := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
  have hgram : (blockTraceGram a p b').det =
      ∏ t, (LinearMap.BilinForm.toMatrix (b t) (traceForm t)).det := by
    have he : blockTraceGram a p b' = Matrix.reindex e e
        (blockTraceGram a p (blockLieBasis a p b)) := by
      ext i j
      simp only [b', blockTraceGram, Matrix.of_apply, Basis.reindex_apply, reindex_apply,
        submatrix_apply]
    rw [he, Matrix.det_reindex_self, det_blockTraceGram]
  let g := Real.sqrt |(blockTraceGram a p b').det|
  have hg : g ≠ 0 := by
    apply (Real.sqrt_pos.2 (abs_pos.2 ?_)).ne'
    rw [hgram]
    exact Finset.prod_ne_zero_iff.mpr fun t _ ↦
      (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b t)).mp
        (nondegenerate_matrixRealTraceForm_signature (k t) (sig t))
  have hprod := tendsto_finsetProd Finset.univ (fun t _ ↦
    (hasExponentialDensity_signatureTraceHaar (k t) (sig t)).tendsto_basis (expModel t) (b t))
  simp only [one_mul, ← Real.sqrt_prod _ (fun t _ ↦ abs_nonneg _), ← Finset.abs_prod,
    ← hgram] at hprod
  have hlimit : Tendsto (fun ε : ℝ ↦ (unitaryBlockTraceHaar a p).real
      (blockExponentialBox a p b' ε) / (2 * ε) ^ Fintype.card (Σ t, Fin (d t)))
      (𝓝[>] 0) (𝓝 g) := by
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← hd,
      blockExponentialBox_mass a p b e hε]
  have hactual := hμ _ b'
  change Tendsto (fun ε : ℝ ↦ μ.real (blockExponentialBox a p b' ε) /
    (2 * ε) ^ Fintype.card (Σ t, Fin (d t))) (𝓝[>] 0) (𝓝 (c * g)) at hactual
  rw [hq] at hactual
  have hscaled := (tendsto_const_nhds (x := (q : ℝ))).mul hlimit
  simp only [measureReal_nnreal_smul_apply, mul_div_assoc] at hactual
  have hqc := mul_right_cancel₀ hg (tendsto_nhds_unique hscaled hactual)
  have heq : q = c.toNNReal := NNReal.coe_injective (hqc.trans (Real.coe_toNNReal _ hc.le).symm)
  simpa only [heq] using hq

end Langlands.RealReductive
