import Langlands.BaseChange.CyclicInductionCharacter
import Langlands.BaseChange.CyclicInductionSpectrum
import Mathlib.Algebra.BigOperators.Fin

/-! # Galois descent of the resultant in the second transfer factor -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Langlands.Unramified

universe u v

private def orderedPairProduct {n : ℕ} {M : Type*} [CommMonoid M] (R : Fin n → Fin n → M) : M :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, R i j

private theorem orderedPairProduct_dropFirst {n : ℕ} {M : Type*} [CommMonoid M]
    (R : Fin (n + 1) → Fin (n + 1) → M) :
    orderedPairProduct R = (∏ j : Fin n, R 0 j.succ) *
      orderedPairProduct (fun i j => R i.succ j.succ) := by
  unfold orderedPairProduct
  rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  simp_rw [Fin.prod_Ioi_succ]

private theorem orderedPairProduct_dropLast {n : ℕ} {M : Type*} [CommMonoid M]
    (R : Fin (n + 1) → Fin (n + 1) → M) :
    orderedPairProduct R = orderedPairProduct (fun i j => R i.castSucc j.castSucc) *
      ∏ i : Fin n, R i.castSucc (Fin.last n) := by
  have hEmpty : Finset.Ioi (Fin.last n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact (not_lt_of_ge (Fin.le_last j)) (Finset.mem_Ioi.mp hj)
  have hSplit (i : Fin n) :
      (∏ j ∈ Finset.Ioi i.castSucc, R i.castSucc j) =
        (∏ j ∈ Finset.Ioi i, R i.castSucc j.castSucc) * R i.castSucc (Fin.last n) := by
    have hInsert : Finset.Ioi i.castSucc = insert (Fin.last n) (Finset.Ioo i.castSucc (Fin.last n)) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_Ioo]
      constructor
      · intro hj
        rcases lt_or_eq_of_le (Fin.le_last j) with hlt | heq
        · exact Or.inr ⟨hj, hlt⟩
        · exact Or.inl heq
      · rintro (rfl | ⟨hj, _⟩)
        · exact Fin.castSucc_lt_last i
        · exact hj
    have hNotMem : Fin.last n ∉ Finset.Ioo i.castSucc (Fin.last n) := by simp
    rw [hInsert, Finset.prod_insert hNotMem, ← Fin.map_castSuccEmb_Ioi, Finset.prod_map]
    exact mul_comm _ _
  unfold orderedPairProduct
  rw [Fin.prod_univ_castSucc, hEmpty, Finset.prod_empty, mul_one]
  simp_rw [hSplit, Finset.prod_mul_distrib]

section Algebra

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d m : ℕ}

theorem charpolyResultant_entrywiseAut (σ : E ≃ₐ[F] E) (x y : GeneralLinear m E) :
    charpolyResultant (entrywiseAut σ m x) (entrywiseAut σ m y) = σ (charpolyResultant x y) := by
  change Polynomial.resultant (x.val.map σ.toRingHom).charpoly (y.val.map σ.toRingHom).charpoly = _
  rw [Matrix.charpoly_map, Matrix.charpoly_map]
  unfold charpolyResultant
  rw [Polynomial.natDegree_map_eq_of_injective σ.injective,
    Polynomial.natDegree_map_eq_of_injective σ.injective]
  exact Polynomial.resultant_map_map _ _ _ _ σ.toRingHom

theorem charpolyResultant_swap (x y : GeneralLinear m E) :
    charpolyResultant x y = (-1 : E) ^ (m * m) * charpolyResultant y x := by
  unfold charpolyResultant
  rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact Polynomial.resultant_comm _ _ _ _

private theorem neg_one_pow_rank_square : (-1 : E) ^ (m * m) = (-1) ^ m := by
  have h : (m * m) % 2 = m % 2 := by
    rw [Nat.mul_mod]
    have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with hz | ho
    · simp [hz]
    · simp [ho]
  exact (neg_one_pow_eq_pow_mod_two _).trans ((congrArg (fun k : ℕ => (-1 : E) ^ k) h).trans
    (neg_one_pow_eq_pow_mod_two _).symm)

/-- The generator rotates the list of conjugate factors. The `d - 1` pairs involving
the last index are reversed, giving the sign in the Henniart–Herb eigenline. -/
theorem cyclicResultantProduct_map_generator {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E) :
    σ (cyclicResultantProduct σ d γ) = (-1 : E) ^ (m * (d - 1)) * cyclicResultantProduct σ d γ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hσ.pos.ne'
  let x (i : Fin (n + 1)) := entrywiseAut (σ ^ i.val) m γ
  let R (i j : Fin (n + 1)) := charpolyResultant (x i) (x j)
  have hs (i : Fin n) : entrywiseAut σ m (x i.castSucc) = x i.succ := by
    simp only [x, ← entrywiseAut_mul_apply, Fin.val_castSucc, Fin.val_succ, pow_succ']
  have hl : entrywiseAut σ m (x (Fin.last n)) = x 0 := by
    simp only [x, ← entrywiseAut_mul_apply, Fin.val_last, Fin.val_zero, pow_zero]
    rw [← pow_succ', hσ.pow_eq_one]
  have hBoth (i j : Fin n) : σ (R i.castSucc j.castSucc) = R i.succ j.succ := by
    change σ (charpolyResultant (x i.castSucc) (x j.castSucc)) = _
    rw [← charpolyResultant_entrywiseAut, hs, hs]
  have hLast (i : Fin n) : σ (R i.castSucc (Fin.last n)) = R i.succ 0 := by
    change σ (charpolyResultant (x i.castSucc) (x (Fin.last n))) = _
    rw [← charpolyResultant_entrywiseAut, hs, hl]
  have hSwap (i : Fin n) : R i.succ 0 = (-1 : E) ^ (m * m) * R 0 i.succ :=
    charpolyResultant_swap _ _
  change σ (orderedPairProduct R) = (-1 : E) ^ (m * n) * orderedPairProduct R
  calc
    _ = orderedPairProduct (fun i j => R i.succ j.succ) * ∏ i : Fin n, R i.succ 0 := by
      rw [orderedPairProduct_dropLast R]
      simp only [orderedPairProduct, map_mul, map_prod, hBoth, hLast]
    _ = _ := by
      rw [orderedPairProduct_dropFirst R]
      simp_rw [hSwap, Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_one_pow_rank_square,
        ← pow_mul]
      ac_rfl

/-- The product with a nonzero eigenvector descends to a nonzero scalar in the
base field when the restriction is regular semisimple. -/
theorem exists_transferFactorTwo_scalar (b : Module.Basis (Fin d) F E)
    {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ))
    (e : E) (he₀ : e ≠ 0) (he : σ e = (-1) ^ (m * (d - 1)) * e) :
    ∃ a : Fˣ, algebraMap F E (a : F) = e * cyclicResultantProduct σ d γ := by
  let z := cyclicResultantProduct σ d γ
  let s := (-1 : E) ^ (m * (d - 1))
  have hs : s ^ 2 = 1 := by
    change ((-1 : E) ^ (m * (d - 1))) ^ 2 = 1
    rw [← pow_mul, Nat.mul_comm (m * (d - 1)) 2, pow_mul, neg_one_sq, one_pow]
  have hz : z ≠ 0 := cyclicResultantProduct_ne_zero_of_regular_restriction b hσ γ hγ
  have hfixed : σ (e * z) = e * z := by
    rw [map_mul, he, cyclicResultantProduct_map_generator hσ γ]
    change (s * e) * (s * z) = e * z
    calc (s * e) * (s * z) = s ^ 2 * (e * z) := by ring
      _ = _ := by rw [hs, one_mul]
  obtain ⟨a, ha⟩ := hσ.2.2.2.2 (e * z) hfixed
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact mul_ne_zero he₀ hz ha.symm
  exact ⟨Units.mk0 a ha₀, ha⟩

end Algebra

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

/-- The unit-normalized Henniart–Herb factor is defined at every regular image
and is given by the order of the cyclic resultant. -/
def CyclicInductionResultantStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier],
    F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
    ∀ (d m : ℕ) (b : Module.Basis (Fin d) F.Carrier E.Carrier) (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier),
      IsCyclicAlgebra σ d →
    ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ (e : E.Carrier), LocalField.residueNormalizedAbsoluteValue E.Carrier e = 1 →
      σ e = (-1) ^ (m * (d - 1)) * e →
    ∀ (γ : GeneralLinear m E.Carrier), IsRegularSemisimple (restrictionEmbedding b m γ) →
      inductionTransferFactorTwo κ σ d e γ =
        ((κ F.canonicalTopologicalData.uniformizerUnit ^
          E.canonicalTopologicalData.ord (cyclicResultantProduct σ d γ) : Circle) : ℂ)

theorem cyclicInductionResultant : CyclicInductionResultantStatement.{u, v} := by
  intro p _ F E _ _ _ he d m b σ hσ κ hκ e heunit heEig γ hγ
  have he₀ : e ≠ 0 := by
    intro h
    rw [h, map_zero] at heunit
    exact zero_ne_one heunit
  exact inductionTransferFactorTwo_eq_uniformizer_zpow F E κ he hκ σ e heunit γ
    (exists_transferFactorTwo_scalar b hσ γ hγ e he₀ heEig)

end Langlands.BaseChange
