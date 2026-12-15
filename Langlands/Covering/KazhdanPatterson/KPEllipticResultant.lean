import Langlands.Covering.KazhdanPatterson.KPEllipticStarNorm
import Langlands.BaseChange.CyclicInductionMultiplicationResultant
import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.CyclicInductionResultant

/-! # The root-sum discriminant as a norm of cyclic resultants -/

noncomputable section
namespace Langlands.KazhdanPatterson.EllipticStar

open _root_.Polynomial BaseChange JacquetLanglands
open private resultant_minpoly_eq_norm_aeval from Langlands.BaseChange.CyclicInductionMultiplicationResultant

variable {F E : Type} [Field F] [Field E] {r d m : ℕ}

private theorem eval_neg_charpoly (A : Matrix (Fin r) (Fin r) F) [Algebra F E] (x : E) :
    aeval x (-A).charpoly = (-1) ^ r * aeval (-x) A.charpoly := by
  rw [aeval_def, aeval_def, ← eval_map, ← eval_map, ← Matrix.charpoly_map,
    ← Matrix.charpoly_map, Matrix.eval_charpoly, Matrix.eval_charpoly, Matrix.map_neg,
    map_neg, sub_neg_eq_add, ← neg_add', Matrix.det_neg, Fintype.card_fin]
  · rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  · exact map_neg _

variable [CharZero F]

theorem neg_resultant (g : GeneralLinear r F) (hg : IsRegularElliptic g) :
    g.val.charpoly.resultant (-g.val).charpoly =
      2 ^ r * g.val.det * kpRootSumDiscriminant g.val ^ 2 := by
  let P := g.val.charpoly
  let K := AdjoinRoot P
  let : Fact (Irreducible P) := ⟨hg.2⟩
  let : FiniteDimensional F K := (AdjoinRoot.powerBasis hg.2.ne_zero).finite
  let x := AdjoinRoot.root g.val.charpoly
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h := resultant_minpoly_eq_norm_aeval (AdjoinRoot.powerBasis hg.2.ne_zero) (-g.val).charpoly
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic (Matrix.charpoly_monic _)] at h
  obtain ⟨hx, hy⟩ := root_norms g hg
  have hx0 : x ≠ 0 := by
    intro hz
    apply g.det_ne_zero
    exact hx.symm.trans ((congrArg (Algebra.norm F : K →* F) hz).trans Algebra.norm_zero)
  have hd : Module.finrank F K = r := by
    rw [(AdjoinRoot.powerBasis hg.2.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have ht : Algebra.norm F (2 : K) = 2 ^ r := by
    simpa only [hd, map_ofNat] using Algebra.norm_algebraMap (S := K) (2 : F)
  rw [h, eval_neg_charpoly, ← hy, ← hx, ← ht, ← map_mul, ← map_mul]
  apply congrArg (Algebra.norm F : K →* F)
  exact (mul_div_cancel₀ _ (mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) hx0)).symm

variable [Algebra F E] {σ : E ≃ₐ[F] E}

omit [CharZero F] in
private theorem resultant_conj (τ : E ≃ₐ[F] E) (A : Matrix (Fin m) (Fin m) E) (q : F[X]) :
    (A.map τ).charpoly.resultant (q.map (algebraMap F E)) (A.map τ).charpoly.natDegree q.natDegree =
      τ (A.charpoly.resultant (q.map (algebraMap F E))) := by
  let φ := algebraMap F E
  have hq : (q.map φ).map τ.toRingHom = q.map φ := by
    rw [Polynomial.map_map, show τ.toRingHom.comp φ = φ from RingHom.ext τ.commutes]
  change (A.map τ.toRingHom).charpoly.resultant (q.map φ) _ _ = τ.toRingHom _
  rw [Matrix.charpoly_map, ← resultant_map_map, hq, natDegree_map, Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]

omit [CharZero F] in
set_option maxHeartbeats 400000 in
private theorem resultant_norm (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) F E)
    (A : Matrix (Fin m) (Fin m) E) (q : F[X]) :
    (restrictionMatrixAlgHom b m A).charpoly.resultant q =
      Algebra.norm F (A.charpoly.resultant (q.map (algebraMap F E))) := by
  let φ := algebraMap F E
  let P := (restrictionMatrixAlgHom b m A).charpoly
  have hd : P.natDegree = (P.map φ).natDegree := (natDegree_map _).symm
  apply φ.injective
  change φ (P.resultant q) = _
  rw [← resultant_map_map, hd, show P.map φ = _ from charpoly_restrictionMatrixAlgHom hσ b A,
    resultant_prod_left _ _ _ _ (by simp [Matrix.charpoly_monic _ |>.leadingCoeff])
      (by simp), ← prod_pow_apply_eq_norm hσ]
  apply Finset.prod_congr rfl
  intro i _
  exact resultant_conj (σ ^ (i : ℕ)) A q

/-- The square of the root-sum discriminant up to the diagonal factors,
expressed through the resultants against negative Galois conjugates. -/
def CyclicRootSumNorm (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E]
    (d m : ℕ) : Prop :=
  ∀ σ : E ≃ₐ[F] E, IsCyclicAlgebra σ d → ∀ (b : Module.Basis (Fin d) F E)
    (γ : GeneralLinear m E), let g := restrictionEmbedding b m γ
    IsRegularElliptic g →
      2 ^ (m*d) * g.val.det * kpRootSumDiscriminant g.val ^ 2 =
        Algebra.norm F (∏ i : Fin d, γ.val.charpoly.resultant
          (-(entrywiseAut (σ ^ (i : ℕ)) m γ).val).charpoly)

theorem cyclicRootSumNorm : CyclicRootSumNorm F E d m := by
  intro σ hσ b γ g hg
  rw [← neg_resultant g hg]
  change (restrictionMatrixAlgHom b m γ.val).charpoly.resultant
    (-(restrictionMatrixAlgHom b m γ.val)).charpoly = _
  rw [resultant_norm hσ, ← map_neg, charpoly_restrictionMatrixAlgHom hσ,
    resultant_prod_right _ _ _ _ le_rfl (by simp [Matrix.charpoly_monic _ |>.leadingCoeff])]
  apply congrArg (Algebra.norm F)
  apply Finset.prod_congr rfl
  intro i _
  have h : (-γ.val).map (σ ^ (i : ℕ)) = -(entrywiseAut (σ ^ (i : ℕ)) m γ).val := by
    ext j k : 1
    exact map_neg (σ ^ (i : ℕ)) _
  rw [h]

end Langlands.KazhdanPatterson.EllipticStar
