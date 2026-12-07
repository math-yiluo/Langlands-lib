import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesFlatSection
import Langlands.Representation.Archimedean.ComplexGramFormula

/-!
# The flat weight of the Borel subgroup

For the shape `singletons N` (the upper triangular Borel subgroup) the logarithmic weights
`L_l(u a k) = log |a_l|_F` of a flat weight are given on all of `GL_N(F)` by Gram determinants of
the lower rows: `L_l = ([F:ℝ]/2) log (G_l / G_{l+1})`, where `G_i(g) = det (g g^*)` on the rows
and columns `≥ i`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal ComplexConjugate

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

namespace BorelFlatWeight

variable {F : Type} [RCLike F] {N : ℕ}

/-- The Gram determinant `det (x x^*)` of the rows `i, …, N-1` of `x`, as a real number. -/
def gramDet (i : ℕ) (x : Matrix (Fin N) (Fin N) F) : ℝ :=
  RCLike.re (ComplexGramFormula.gram i x (x.map (starRingEnd F)))

theorem contDiff_gramDet (i : ℕ) : ContDiff ℝ ∞ (gramDet (F := F) (N := N) i) := by
  have he : ∀ p q : Fin N, ContDiff ℝ ∞ (fun x : Matrix (Fin N) (Fin N) F => x p q) :=
    fun p q => (LinearMap.toContinuousLinearMap
      ({ toFun := fun A => A p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Matrix (Fin N) (Fin N) F →ₗ[ℝ] F)).contDiff
  have hc : ∀ p q : Fin N,
      ContDiff ℝ ∞ (fun x : Matrix (Fin N) (Fin N) F => starRingEnd F (x p q)) :=
    fun p q => by
      simpa [Function.comp_def] using (RCLike.conjCLE (K := F)).contDiff.comp (he p q)
  have hG : ∀ p q : Fin N, ContDiff ℝ ∞ (fun x : Matrix (Fin N) (Fin N) F =>
      ComplexGramFormula.paddedGram i x (x.map (starRingEnd F)) p q) := by
    intro p q
    simp only [ComplexGramFormula.paddedGram, Matrix.of_apply]
    split_ifs
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
      exact ContDiff.sum fun k _ => (he p k).mul (hc q k)
    · exact contDiff_const
  have hdet : ContDiff ℝ ∞ (fun x : Matrix (Fin N) (Fin N) F =>
      ComplexGramFormula.gram i x (x.map (starRingEnd F))) := by
    simp only [ComplexGramFormula.gram, Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun j _ => hG _ _)
  exact (RCLike.reCLM : F →L[ℝ] ℝ).contDiff.comp hdet

theorem diagonalTail_map (f : F →+* F) (i : ℕ) (b : Matrix (Fin N) (Fin N) F) :
    GramFormula.diagonalTail i (b.map f) = f (GramFormula.diagonalTail i b) := by
  simp only [GramFormula.diagonalTail, map_prod, Matrix.map_apply]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- For `b` upper triangular and `κ` unitary, `G_i(b κ) = ‖∏_{l ≥ i} b_{ll}‖²`. -/
theorem gramDet_mul {b κ : Matrix (Fin N) (Fin N) F} (hb : b.IsUpperTriangular)
    (hκ : κ * star κ = 1) (i : ℕ) :
    gramDet i (b * κ) = ‖GramFormula.diagonalTail i b‖ ^ 2 := by
  have hbc : (b.map (starRingEnd F)).IsUpperTriangular := fun p q h => by
    simp [Matrix.map_apply, hb h]
  have hκc : κ * Matrix.transpose (κ.map (starRingEnd F)) = 1 := by
    rw [← hκ]
    congr 1
  rw [gramDet, Matrix.map_mul, ComplexGramFormula.gram_mul hb hbc hκc, diagonalTail_map,
    RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The block diagonal matrix of a Levi element of the singleton shape is the diagonal matrix of
its `1 × 1` entries. -/
theorem leviEmbedding_val (m : (BlockShape.singletons N).Levi F) :
    ((BlockShape.singletons N).leviEmbedding F m).val =
      Matrix.diagonal fun l => (m l).val 0 0 := by
  have key : ∀ i j : Fin N,
      (BlockShape.singletons N).leviEmbedding F m
        ((BlockShape.singletons N).index i 0) ((BlockShape.singletons N).index j 0) =
      Matrix.diagonal (fun l => (m l).val 0 0) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [BlockShape.leviEmbedding_apply_same, Matrix.diagonal_apply_eq]
    · rw [(BlockShape.singletons N).leviEmbedding_apply_ne F _ _ _ hij,
        Matrix.diagonal_apply_ne _ hij]
  ext i j
  have hk := key i j
  rwa [BlockShape.singletons_index, BlockShape.singletons_index] at hk

theorem det_eq_entry (m : (BlockShape.singletons N).Levi F) (l : Fin N) :
    ((m l).val : Matrix (Fin 1) (Fin 1) F).det = (m l).val 0 0 :=
  Matrix.det_unique _

theorem entry_ne_zero (m : (BlockShape.singletons N).Levi F) (l : Fin N) :
    (m l).val 0 0 ≠ 0 := by
  rw [← det_eq_entry]
  exact (Matrix.isUnits_det_units (m l)).ne_zero

/-- The Gram determinants at `u a k`: `G_i(u a k) = ∏_{l ≥ i} |a_l|²`. -/
theorem gramDet_iwasawa (u : (BlockShape.singletons N).unipotentSubgroup F)
    (m : (BlockShape.singletons N).Levi F) (k : unitaryCompact F N) (i : ℕ) :
    gramDet i (u.val * (BlockShape.singletons N).leviEmbedding F m * k.val).val =
      GramFormula.diagonalTail i (Matrix.diagonal fun l => ‖(m l).val 0 0‖ ^ 2) := by
  have hu : u.val ∈ upperUnipotent N F := BlockShape.singletons_unipotentSubgroup F ▸ u.2
  have hb : (u.val.val * Matrix.diagonal fun l => (m l).val 0 0).IsUpperTriangular := by
    intro p q hqp
    rw [Matrix.mul_diagonal, hu.1 hqp, zero_mul]
  have hk : k.val.val * star k.val.val = 1 := Matrix.mem_unitaryGroup_iff.mp k.2
  rw [Units.val_mul, Units.val_mul, leviEmbedding_val, gramDet_mul hb hk,
    GramFormula.diagonalTail, GramFormula.diagonalTail, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs
  · rw [Matrix.mul_diagonal, hu.2 l, one_mul, Matrix.diagonal_apply_eq]
  · simp

theorem gramDet_pos (g : Langlands.GeneralLinear N F) (i : ℕ) : 0 < gramDet i g.val := by
  obtain ⟨u, m, k, rfl⟩ :=
    exists_unipotent_mul_levi_mul_compact (B := BlockShape.singletons N) g
  rw [gramDet_iwasawa, GramFormula.diagonalTail]
  refine Finset.prod_pos fun l _ => ?_
  split_ifs
  · rw [Matrix.diagonal_apply_eq]
    exact pow_pos (norm_pos_iff.mpr (entry_ne_zero m l)) 2
  · exact one_pos

/-- The logarithmic weight `L_l = ([F:ℝ]/2) log (G_l / G_{l+1})`. -/
def logWeight (l : Fin N) (g : Langlands.GeneralLinear N F) : ℝ :=
  (Module.finrank ℝ F / 2 : ℝ) * Real.log (gramDet l g.val / gramDet ((l : ℕ) + 1) g.val)

theorem smooth_logWeight (l : Fin N) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℝ) ∞ (logWeight (F := F) l) := by
  intro g
  have h1 := gramDet_pos g l
  have h2 := gramDet_pos g ((l : ℕ) + 1)
  have hφ : ContDiffAt ℝ ∞ (fun x : Matrix (Fin N) (Fin N) F =>
      (Module.finrank ℝ F / 2 : ℝ) * Real.log (gramDet l x / gramDet ((l : ℕ) + 1) x))
      g.val := by
    refine contDiffAt_const.mul (ContDiffAt.log ?_ (div_pos h1 h2).ne')
    exact (contDiff_gramDet _).contDiffAt.div (contDiff_gramDet _).contDiffAt h2.ne'
  exact hφ.comp_contMDiffAt (Units.contMDiff_val (𝕜 := ℝ) (n := ∞) g)

theorem logWeight_iwasawa (l : Fin N) (u : (BlockShape.singletons N).unipotentSubgroup F)
    (m : (BlockShape.singletons N).Levi F) (k : unitaryCompact F N) :
    logWeight l (u.val * (BlockShape.singletons N).leviEmbedding F m * k.val) =
      Real.log (((normalizedDeterminantAbs F ((BlockShape.singletons N).size l) (m l) :
        ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  have hP := gramDet_pos (u.val * (BlockShape.singletons N).leviEmbedding F m * k.val)
    ((l : ℕ) + 1)
  rw [gramDet_iwasawa] at hP
  rw [logWeight, gramDet_iwasawa, gramDet_iwasawa, GramFormula.diagonalTail_succ _ l,
    Matrix.diagonal_apply_eq, mul_div_assoc, div_self hP.ne', mul_one, normalizedDeterminantAbs_apply,
    det_eq_entry, Real.log_pow, Real.log_pow]
  push_cast
  ring

end BorelFlatWeight

variable {F : Type} [RCLike F] {N : ℕ}

open BorelFlatWeight in
/-- The flat weight of the Borel subgroup (`singletons N`), built from Gram determinants. -/
def borelFlatWeight : FlatWeight F (BlockShape.singletons N) where
  L := logWeight
  smooth := smooth_logWeight
  iwasawa := logWeight_iwasawa

end Langlands.NormalizedIntertwining.Archimedean
