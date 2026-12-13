import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest

/-! # Nonvanishing of the entries of the quadratic star sign -/

namespace Langlands.KazhdanPatterson

open _root_.Polynomial JacquetLanglands

private theorem rootSum_map {F E : Type} [Field F] [Field E] (φ : F →+* E)
    {r : ℕ} (g : Matrix (Fin r) (Fin r) F) :
    φ (kpRootSumDiscriminant g) = kpRootSumDiscriminant (g.map φ) := by
  unfold kpRootSumDiscriminant
  rw [RingHom.map_det]
  congr 1
  ext p q
  change φ (kpSkewDerivationMatrix g p q) = _
  simp only [kpSkewDerivationMatrix, Matrix.map_apply]
  split_ifs <;> simp

/-- The extra root-sum factor varies continuously as a polynomial in the matrix entries. -/
theorem continuous_kpRootSumDiscriminant {F : Type} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (r : ℕ) :
    Continuous (kpRootSumDiscriminant (F := F) (r := r)) := by
  have h : Continuous (kpSkewDerivationMatrix (F := F) (r := r)) := by
    refine continuous_matrix fun p q => ?_
    unfold kpSkewDerivationMatrix
    split_ifs <;> fun_prop
  exact h.matrix_det

/-- If a positive even power is regular semisimple, the root-sum discriminant and
both arguments of every factor of the quadratic sign are nonzero. -/
def KPStarSignNonvanishingStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {r n : ℕ}, n ≠ 0 → Even n →
  ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
    kpRootSumDiscriminant x.val ≠ 0 ∧
      ∀ {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] (u : E),
        aeval u x.val.charpoly = 0 → u ≠ 0 ∧ kpStarSecondEntry r x.val.charpoly u ≠ 0

theorem kpStarSignNonvanishing : KPStarSignNonvanishingStatement := by
  intro F _ _ r n _ he x hx
  let L := AlgebraicClosure F
  let φ : GeneralLinear r F →* GeneralLinear r L :=
    Matrix.GeneralLinearGroup.map (algebraMap F L)
  have hs : (φ x).val.charpoly.Separable := by
    change (x.val.map (algebraMap F L)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact (kpRegular_of_regular_pow hx).map
  obtain ⟨w, d, -, hw⟩ := BaseChange.WeylTorus.exists_mul_eq_diagonal_mul (φ x).val hs
    (IsAlgClosed.splits _)
  let b := w * φ x * w⁻¹
  have hb : b.val = Matrix.diagonal d := by
    change w.val * (φ x).val * w⁻¹.val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have hd : Function.Injective (fun i => (d i) ^ n) := by
    have hp : (φ (x ^ n)).val.charpoly.Separable := by
      change ((x ^ n).val.map (algebraMap F L)).charpoly.Separable
      rw [Matrix.charpoly_map]
      exact hx.map
    have hpow : b ^ n = w * φ (x ^ n) * w⁻¹ := by
      rw [map_pow φ]
      exact conj_pow (a := w) (b := φ x) (i := n)
    have hp' : (b ^ n).val.charpoly.Separable := by
      rw [hpow, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
      exact hp
    rw [Units.val_pow_eq_pow_val, hb, Matrix.diagonal_pow, Matrix.charpoly_diagonal,
      Polynomial.separable_prod_X_sub_C_iff] at hp'
    exact hp'
  have hu : ∀ i, d i ≠ 0 := by
    obtain ⟨v, hv⟩ := Matrix.isUnit_diagonal.mp (hb ▸ b.isUnit)
    intro i
    rw [← hv]
    exact (Units.map (Pi.evalMonoidHom (fun _ : Fin r => L) i) v).ne_zero
  have hneg (i j : Fin r) : -d i ≠ d j := by
    intro hij
    have heq : i = j := hd (by dsimp only; rw [← hij, he.neg_pow])
    subst j
    exact hu i (neg_eq_self.mp hij)
  have hχ : x.val.charpoly.map (algebraMap F L) = ∏ j, (X - C (d j)) := by
    rw [← Matrix.charpoly_map]
    change (φ x).val.charpoly = _
    rw [← BaseChange.charpoly_conj w⁻¹, inv_inv, hb, Matrix.charpoly_diagonal]
  constructor
  · have hR : algebraMap F L (kpRootSumDiscriminant x.val) =
        ∏ p : KPIndexPair r, (d p.1.1 + d p.1.2) := by
      rw [rootSum_map]
      change kpRootSumDiscriminant (φ x).val = _
      rw [← kpRootSumDiscriminant_conj w⁻¹, inv_inv, hb, kpRootSumDiscriminant_diagonal]
    intro hz
    rw [hz, map_zero] at hR
    refine (Finset.prod_ne_zero_iff.mpr (fun p _ => ?_)) hR.symm
    exact fun h => hneg _ _ (neg_eq_of_add_eq_zero_right h)
  · intro E _ _ _ u hroot
    let e : E →ₐ[F] L := IsAlgClosed.lift
    have h (z : E) : aeval z x.val.charpoly = 0 → ∃ j, e z = d j := by
      intro hz
      have hh : aeval (e z) x.val.charpoly = 0 := by rw [aeval_algHom_apply, hz, map_zero]
      rw [← eval_map_algebraMap, hχ, eval_prod] at hh
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hh
      exact ⟨j, by simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using hj⟩
    obtain ⟨i, hi⟩ := h u hroot
    have hz : u ≠ 0 := fun h0 => hu i (hi.symm.trans (by rw [h0, map_zero]))
    have h2 : (2 : E) ≠ 0 := fun h0 => two_ne_zero (α := L) (by rw [← map_ofNat e, h0, map_zero])
    refine ⟨hz, div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_)
      (mul_ne_zero h2 hz)⟩
    intro h0
    obtain ⟨j, hj⟩ := h (-u) h0
    rw [map_neg, hi] at hj
    exact hneg i j hj

end Langlands.KazhdanPatterson
