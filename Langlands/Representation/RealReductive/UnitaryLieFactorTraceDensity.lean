import Langlands.Representation.RealReductive.UnitaryLieBoostHaarFactors
import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.StdBasis

/-!
# Trace density of product Haar measures

The exponential boxes of a basis built from the signature factors are products
of the component boxes. The Gram determinant for the product trace form factors
in the same basis.
-/

open Filter Langlands.LinearLieGroup Langlands.Shimura Matrix MeasureTheory
  MeasureTheory.Measure Metric Set
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → ℕ)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "U" i:max => signatureUnitary n (p i)
local notation "L" => unitaryLie ι n p
local notation "V" i:max => skewCommutant (signatureAdjoint n (p i)) (1 : M)
local notation "B" i:max => LinearMap.BilinForm.restrict (matrixRealTraceForm n) (V i)
local notation "hG" => isExpLieAlgebra_unitaryLie ι n p
local notation "hU" i:max => isExpLieAlgebra_signatureUnitary n (p i)
local notation "BG" => unitaryTraceForm ι n p

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

omit [Fintype ι] in
/-- Evaluation identifies the product Lie algebra with the family of
skew-adjoint Lie algebras of its signature factors. -/
def unitaryLieFactorLinearEquiv : L ≃ₗ[ℝ] (∀ i, V i) where
  toFun X i :=
    ⟨X.val i, congrFun ((mem_unitaryLie_iff X.val).1 X.property) i, Commute.one_right _⟩
  invFun X :=
    ⟨fun i => (X i).val, (mem_unitaryLie_iff _).2 (funext fun i => (X i).property.1)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ => Subtype.ext rfl
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext rfl

private theorem unitaryProductFactorEquiv_exp (X : L) (i : ι) :
    unitaryProductFactorEquiv p ((hG).expG X) i =
      (hU i).expG (unitaryLieFactorLinearEquiv p X i) := by
  let e : A →ₐ[ℝ] M := Pi.evalAlgHom ℝ (fun _ : ι => M) i
  apply Subtype.ext
  apply Units.ext
  change e (NormedSpace.exp (X.val : A)) = NormedSpace.exp (e X.val)
  apply NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (𝔸 := A) (𝔹 := M) e
    e.toLinearMap.continuous_of_finiteDimensional
  let : PseudoMetricSpace A := (productMatricesNormedRing ι n).toPseudoMetricSpace
  exact (NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _

private theorem basisBox_eq {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin d) ℝ E) {ε : ℝ} (hε : 0 < ε) :
    b.equivFun.symm '' ball 0 ε = {x | ∀ k, |b.repr x k| < ε} := by
  ext x
  rw [b.equivFun.image_symm_eq_preimage, Set.mem_preimage, Metric.mem_ball,
    dist_pi_lt_iff hε]
  simp only [Real.dist_eq, Pi.zero_apply, sub_zero, Set.mem_ofPred_eq,
    Module.Basis.equivFun_apply]

/-- In the real trace form, the matrix exponential and exponential Lie group
definitions of the shrinking boxes give the same density. -/
theorem hasTraceDensity_unitaryLie_iff (μ : Measure G) (c : ℝ) :
    HasTraceDensity ι n μ (unitaryMatrices ι n p) L c ↔
      (hG).HasExponentialDensity μ BG c := by
  have heq (b : Module.Basis (Fin (Module.finrank ℝ L)) ℝ L)
      {ε : ℝ} (hε : 0 < ε) :
      unitaryMatrices ι n p ⁻¹'
        ((fun X : L => NormedSpace.exp (X.val : A)) '' {X | ∀ k, |b.repr X k| < ε}) =
        (hG).exponentialBox b ε := by
    rw [IsExpLieAlgebra.exponentialBox, Set.image_comp, basisBox_eq b hε]
    ext g
    constructor
    · rintro ⟨X, hX, hXg⟩
      exact ⟨X, hX, Subtype.ext (Units.ext hXg)⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, hX, rfl⟩
  have hgram (b : Module.Basis (Fin (Module.finrank ℝ L)) ℝ L) :
      LinearMap.BilinForm.toMatrix b BG =
        Matrix.of (fun i j => ∑ k, (trace ((b i).val k * (b j).val k)).re) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply]
    rfl
  unfold HasTraceDensity IsExpLieAlgebra.HasExponentialDensity
  simp only [hgram, measureReal_def]
  refine forall_congr' fun b => tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  rw [heq b hε]

variable [DecidableEq ι]

private def unitaryProductLieBasis {d : ι → ℕ}
    (b : ∀ i, Module.Basis (Fin (d i)) ℝ (V i)) :
    Module.Basis (Σ i, Fin (d i)) ℝ L :=
  (Pi.basis b).map (unitaryLieFactorLinearEquiv p).symm

omit [DecidableEq ι] in
private theorem preimage_unitaryProduct_exponentialBox {d : ι → ℕ}
    (b : ∀ i, Module.Basis (Fin (d i)) ℝ (V i)) {D : ℕ}
    (e : (Σ i, Fin (d i)) ≃ Fin D) {ε : ℝ} (hε : 0 < ε) :
    (unitaryProductFactorEquiv p).symm ⁻¹'
        ((hG).exponentialBox ((unitaryProductLieBasis p b).reindex e) ε) =
      Set.univ.pi (fun i => (hU i).exponentialBox (b i) ε) := by
  have hcoords (X : L) :
      (∀ k, |((unitaryProductLieBasis p b).reindex e).repr X k| < ε) ↔
        ∀ i j, |(b i).repr (unitaryLieFactorLinearEquiv p X i) j| < ε := by
    simp only [unitaryProductLieBasis, Module.Basis.repr_reindex_apply,
      Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Pi.basis_repr]
    simpa only [Sigma.forall] using
      (e.symm.surjective.forall
        (p := fun j => |(b j.1).repr (unitaryLieFactorLinearEquiv p X j.1) j.2| < ε)).symm
  simp only [IsExpLieAlgebra.exponentialBox, Set.image_comp, basisBox_eq _ hε]
  ext u
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, hXu⟩ i
    refine ⟨unitaryLieFactorLinearEquiv p X i, (hcoords X).1 hX i, ?_⟩
    rw [← unitaryProductFactorEquiv_exp p X i, hXu, ContinuousMulEquiv.apply_symm_apply]
  · intro hu
    choose X hX he using hu
    refine ⟨(unitaryLieFactorLinearEquiv p).symm X, (hcoords _).2 ?_, ?_⟩
    · simpa only [LinearEquiv.apply_symm_apply] using hX
    · apply (unitaryProductFactorEquiv p).injective
      funext i
      rw [unitaryProductFactorEquiv_exp, LinearEquiv.apply_symm_apply, he,
        ContinuousMulEquiv.apply_symm_apply]

private theorem det_unitaryProductLieBasis {d : ι → ℕ}
    (b : ∀ i, Module.Basis (Fin (d i)) ℝ (V i)) :
    (LinearMap.BilinForm.toMatrix (unitaryProductLieBasis p b) BG).det =
      ∏ i, (LinearMap.BilinForm.toMatrix (b i) (B i)).det := by
  let gram (i : ι) := LinearMap.BilinForm.toMatrix (b i) (B i)
  have hgram : LinearMap.BilinForm.toMatrix (unitaryProductLieBasis p b) BG =
      Matrix.blockDiagonal' gram := by
    ext ⟨i, a⟩ ⟨j, c⟩
    simp only [LinearMap.BilinForm.toMatrix_apply, unitaryProductLieBasis,
      Module.Basis.map_apply, Pi.basis_apply]
    change (∑ k, (trace (((Pi.single i (b i a) : ∀ t, V t) k).val *
      ((Pi.single j (b j c) : ∀ t, V t) k).val)).re) = _
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst j
        rw [Matrix.blockDiagonal'_apply_eq, Pi.single_eq_same, Pi.single_eq_same]
        change _ = LinearMap.BilinForm.toMatrix (b i) (B i) a c
        rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply]
        exact (matrixRealTraceForm_apply n _ _).symm
      · rw [Matrix.blockDiagonal'_apply_ne gram a c hij, Pi.single_eq_of_ne hij]
        simp
    · intro k _ hki
      rw [Pi.single_eq_of_ne hki]
      simp
    · simp
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [hgram, (Matrix.blockTriangular_blockDiagonal' gram).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : Fin (d i) ≃ {j : Σ j, Fin (d j) // j.1 = i} :=
    { toFun := fun a => ⟨⟨i, a⟩, rfl⟩
      invFun := fun a => a.property ▸ a.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨j, a⟩, h⟩
        change j = i at h
        subst j
        rfl }
  have he : Matrix.reindex e.symm e.symm ((Matrix.blockDiagonal' gram).toSquareBlock
      Sigma.fst i) = gram i := by
    ext a c
    exact Matrix.blockDiagonal'_apply_eq gram i a c
  change _ = (gram i).det
  rw [← he, Matrix.det_reindex_self]

variable
  [mU : ∀ i : ι, MeasurableSpace (signatureUnitary n (p i))]
  [bU : ∀ i : ι, BorelSpace (signatureUnitary n (p i))]

private local instance (r : ℕ) : SecondCountableTopology (signatureUnitary n r) :=
  secondCountableTopology_subgroup _

/-- Factor trace scales multiply for the product unitary group. -/
theorem hasTraceDensity_unitaryLieFactorProductMeasure (μ : ∀ i, Measure (U i))
    [∀ i, IsHaarMeasure (μ i)] (c : ι → ℝ)
    (hμ : ∀ i, (hU i).HasExponentialDensity (μ i) (B i) (c i)) :
    HasTraceDensity ι n (unitaryLieFactorProductMeasure p μ)
      (unitaryMatrices ι n p) L (∏ i, c i) := by
  let (i : ι) : LocallyCompactSpace (U i) := (hU i).locallyCompactSpace
  let (i : ι) : SigmaFinite (μ i) := inferInstance
  let μG := unitaryLieFactorProductMeasure p μ
  let : IsHaarMeasure μG := isHaarMeasure_unitaryLieFactorProductMeasure p μ
  obtain ⟨cG, _, hcG⟩ := (hG).exists_hasExponentialDensity μG BG
    (unitaryTraceForm_nondegenerate ι n p)
  let d (i : ι) := Module.finrank ℝ (V i)
  let b (i : ι) : Module.Basis (Fin (d i)) ℝ (V i) := Module.finBasis ℝ (V i)
  let e := Fintype.equivFin (Σ i, Fin (d i))
  let bG := (unitaryProductLieBasis p b).reindex e
  have hcard : Fintype.card (Σ i, Fin (d i)) = ∑ i, d i := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
  have hgram : (LinearMap.BilinForm.toMatrix bG BG).det =
      ∏ i, (LinearMap.BilinForm.toMatrix (b i) (B i)).det := by
    have hreindex : LinearMap.BilinForm.toMatrix bG BG = Matrix.reindex e e
        (LinearMap.BilinForm.toMatrix (unitaryProductLieBasis p b) BG) := by
      ext i j
      simp only [bG, LinearMap.BilinForm.toMatrix_apply, Module.Basis.reindex_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hreindex, Matrix.det_reindex_self, det_unitaryProductLieBasis]
  have hmass (ε : ℝ) (hε : 0 < ε) : μG.real ((hG).exponentialBox bG ε) =
      ∏ i, (μ i).real ((hU i).exponentialBox (b i) ε) := by
    let eG : (∀ i, U i) ≃ᵐ G :=
      (unitaryProductFactorEquiv p).symm.toHomeomorph.toMeasurableEquiv
    simp only [measureReal_def]
    change ((Measure.pi μ).map eG ((hG).exponentialBox bG ε)).toReal = _
    rw [eG.map_apply]
    change ((Measure.pi μ) ((unitaryProductFactorEquiv p).symm ⁻¹'
      ((hG).exponentialBox bG ε))).toReal = _
    rw [preimage_unitaryProduct_exponentialBox p b e hε,
      Measure.pi_pi, ENNReal.toReal_prod]
  have hprod := tendsto_finsetProd Finset.univ (fun i _ => hμ i (b i))
  rw [Finset.prod_mul_distrib, ← Real.sqrt_prod _ (fun i _ => abs_nonneg _),
    ← Finset.abs_prod, ← hgram] at hprod
  have hlim : Tendsto (fun ε : ℝ => μG.real ((hG).exponentialBox bG ε) /
      (2 * ε) ^ Fintype.card (Σ i, Fin (d i))) (𝓝[>] 0)
      (𝓝 ((∏ i, c i) * Real.sqrt |(LinearMap.BilinForm.toMatrix bG BG).det|)) := by
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← hcard, hmass ε hε]
  have hgram0 : Real.sqrt |(LinearMap.BilinForm.toMatrix bG BG).det| ≠ 0 :=
    (Real.sqrt_pos.2 (abs_pos.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bG).1
      (unitaryTraceForm_nondegenerate ι n p)))).ne'
  have hc : cG = ∏ i, c i := mul_right_cancel₀ hgram0
    (tendsto_nhds_unique (hcG.tendsto_basis hG bG) hlim)
  exact (hasTraceDensity_unitaryLie_iff p μG _).2 (hc ▸ hcG)

end

end Langlands.RealReductive
