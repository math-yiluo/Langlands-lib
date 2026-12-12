import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.BaseChange.WeylTorusConjugatorHeight
import Langlands.KTheory.HilbertNormResidueNormProof
import Langlands.KTheory.HilbertNormResidueQuadraticProof

/-! # Norms in the elliptic star sign -/

noncomputable section

namespace Langlands.KazhdanPatterson.EllipticStar

open _root_.Polynomial JacquetLanglands GeneralLinear LocalClassField KTheory LocalField

variable {F : Type} [Field F] [CharZero F] {r : ℕ}

private theorem primitiveTwo (K : Type) [Field K] [CharZero K] :
    (primitiveRoots 2 K).Nonempty :=
  ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0
    (by decide))⟩

/-- The projection formula for the quadratic Hilbert symbol in the spectral local field. -/
theorem hilbert_norm [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] (x : Lˣ) (a : Fˣ) :
    letI := FiniteExtension.normedField F L
    letI := FiniteExtension.valuativeRel F L
    haveI := FiniteExtension.isLocalField F L
    haveI := charZero_of_injective_algebraMap (algebraMap F L).injective
    hilbertSymbol L x (Units.map (algebraMap F L).toMonoidHom a) =
      hilbertSymbol F (normUnits F L x) a := by
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  have := FiniteExtension.isLocalField F L
  have := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation L) := by
    constructor
    intro x y
    simp only [Valuation.comap_apply]
    rw [← Valuation.vle_iff_le, ← Valuation.vle_iff_le]
    exact (FiniteExtension.algebraMap_vle_iff F L x y).symm
  have h := hilbertNormResidueNorm F L 2 (primitiveTwo F) (primitiveTwo L) x a
  rw [hilbertNormResidue_quadratic, hilbertNormResidue_quadratic, map_intCast] at h
  exact Units.ext (Int.cast_injective (α := L) h)

private theorem prod_ordered_pairs {r : ℕ} {A : Type*} [CommMonoid A]
    (f : Fin r → Fin r → A) (hf : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = ∏ p : KPIndexPair r, f p.1.1 p.1.2 * f p.1.2 p.1.1 := by
  classical
  have hswap :
      (∏ p : Fin r × Fin r, if p.2 < p.1 then f p.1 p.2 else 1) =
        ∏ p : Fin r × Fin r, if p.1 < p.2 then f p.2 p.1 else 1 :=
    Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  rw [← Fintype.prod_prod_type' f]
  calc
    _ = ∏ p : Fin r × Fin r, (if p.1 < p.2 then f p.1 p.2 else 1) *
          (if p.2 < p.1 then f p.1 p.2 else 1) := by
      apply Finset.prod_congr rfl
      intro ⟨i, j⟩ _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.asymm]
      · simp [hf]
      · simp [hji, hji.asymm]
    _ = _ := by
      rw [Finset.prod_mul_distrib, hswap, ← Finset.prod_filter, ← Finset.prod_filter,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_subtype _ (by simp) _

omit [CharZero F] in
private theorem map_kpRootSumDiscriminant {E : Type} [Field E] (φ : F →+* E)
    {r : ℕ} (g : Matrix (Fin r) (Fin r) F) :
    φ (kpRootSumDiscriminant g) = kpRootSumDiscriminant (g.map φ) := by
  rw [kpRootSumDiscriminant, kpRootSumDiscriminant, RingHom.map_det]
  congr 1
  ext p q
  change φ (kpSkewDerivationMatrix g p q) = _
  simp only [kpSkewDerivationMatrix, Matrix.map_apply]
  split_ifs <;> simp

omit [CharZero F] in
private theorem rootEquiv (P : F[X]) (E : Type) [Field E] [Algebra F E]
    (d : Fin r → E) (hd : Function.Injective d)
    (hp : P.map (algebraMap F E) = ∏ j, (X - C (d j))) :
    ∃ e : Fin r ≃ (AdjoinRoot P →ₐ[F] E), ∀ i, e i (AdjoinRoot.root P) = d i := by
  have h (i) : P.eval₂ (algebraMap F E) (d i) = 0 := by
    rw [eval₂_eq_eval_map, hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let f (i) := AdjoinRoot.liftAlgHom P (Algebra.ofId F E) (d i) (h i)
  have hf i : f i (AdjoinRoot.root P) = d i := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨Equiv.ofBijective f ⟨fun i j he => hd (by rw [← hf, ← hf j, he]), ?_⟩, hf⟩
  intro ϕ
  have hz := AdjoinRoot.aeval_algHom_eq_zero P ϕ
  rw [aeval_def, eval₂_eq_eval_map, hp, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  refine ⟨i, AdjoinRoot.algHom_ext ((hf i).trans ?_)⟩
  symm
  simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using hi

private theorem evalPair {E : Type} [Field E] [Algebra F E] (P : F[X])
    (d : Fin r → E) (hp : P.map (algebraMap F E) = ∏ j, (X - C (d j)))
    (i : Fin r) (hi : d i ≠ 0) :
    (-1) ^ r * aeval (-d i) P / (2 * d i) = ∏ j, if i = j then 1 else d i + d j := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  rw [aeval_def, eval₂_eq_eval_map, hp, eval_prod]
  simp only [eval_sub, eval_X, eval_C, show ∀ j, -d i - d j = -(d i + d j) by intro j; ring]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]
  apply (div_eq_iff (mul_ne_zero two_ne_zero hi)).2
  rw [← Finset.mul_prod_erase Finset.univ (fun j => d i + d j) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => if i = j then 1 else d i + d j)
      (Finset.mem_univ i), ite_eq_left rfl, one_mul, ← two_mul, mul_comm]
  exact congrArg (· * (2 * d i)) (Finset.prod_congr rfl fun j hj =>
    (ite_eq_right (Finset.mem_erase.mp hj).1.symm).symm)

/-- The second argument of the elliptic symbol has norm equal to the square
of the product of the pairwise sums. -/
theorem root_norms (g : GeneralLinear r F) (hg : IsRegularElliptic g) :
    let P := g.val.charpoly
    letI : Fact (Irreducible P) := ⟨hg.2⟩
    letI : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hg.2.ne_zero).finite
    let x := AdjoinRoot.root P
    Algebra.norm F x = g.val.det ∧
      Algebra.norm F ((-1) ^ r * aeval (-x) P / (2 * x)) = kpRootSumDiscriminant g.val ^ 2 := by
  classical
  intro P x
  let : Fact (Irreducible P) := ⟨hg.2⟩
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hg.2.ne_zero).finite
  have hx : Algebra.norm F x = g.val.det := by
    change Algebra.norm F (AdjoinRoot.powerBasis hg.2.ne_zero).gen = _
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      AdjoinRoot.minpoly_powerBasis_gen_of_monic (Matrix.charpoly_monic _),
      Matrix.det_eq_sign_charpoly_coeff]
    simp [AdjoinRoot.powerBasis_dim, Matrix.charpoly_natDegree_eq_dim]
  refine ⟨hx, ?_⟩
  have hx0 : x ≠ 0 := by
    intro h
    apply g.det_ne_zero
    rw [← hx, h, Algebra.norm_zero]
  let E := AlgebraicClosure F
  let φ := algebraMap F E
  let G := Matrix.GeneralLinearGroup.map φ g
  have hG : G.val.charpoly = P.map φ := Matrix.charpoly_map _ _
  obtain ⟨q,d,hd,hq⟩ := BaseChange.WeylTorus.exists_mul_eq_diagonal_mul G.val
    (hG.symm ▸ hg.1.map) (IsAlgClosed.splits _)
  have he : (q * G * q⁻¹).val = Matrix.diagonal d := by
    change q.val * G.val * q⁻¹.val = _
    rw [hq, mul_assoc, Units.mul_inv, mul_one]
  have hp : P.map φ = ∏ j, (X - C (d j)) := by
    rw [← hG, ← BaseChange.charpoly_conj q⁻¹, inv_inv, he, Matrix.charpoly_diagonal]
  have hR : φ (kpRootSumDiscriminant g.val) = ∏ p : KPIndexPair r, (d p.1.1 + d p.1.2) := by
    rw [map_kpRootSumDiscriminant]
    change kpRootSumDiscriminant G.val = _
    rw [← kpRootSumDiscriminant_conj q⁻¹, inv_inv, he, kpRootSumDiscriminant_diagonal]
  obtain ⟨e,he'⟩ := rootEquiv P E d hd hp
  apply φ.injective
  rw [map_pow, hR, Algebra.norm_eq_prod_embeddings F E, ← e.prod_comp]
  let f (i j : Fin r) := if i = j then 1 else d i + d j
  trans ∏ i, ∏ j, f i j
  · apply Finset.prod_congr rfl
    intro i _
    have hi : e i x = d i := he' i
    rw [map_div₀, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply, map_neg,
      map_mul, map_ofNat, hi]
    exact evalPair P d hp i (hi ▸ (map_ne_zero (e i)).2 hx0)
  rw [prod_ordered_pairs f (by simp [f]), ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  simp only [f, ite_eq_right (ne_of_lt p.2), ite_eq_right (ne_of_gt p.2), pow_two, add_comm (d p.1.2)]

end Langlands.KazhdanPatterson.EllipticStar
