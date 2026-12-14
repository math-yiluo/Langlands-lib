import Langlands.Covering.KazhdanPatterson.KPUnitHeckeOdd

/-! # Trace calculations for a quadratic torsion block -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Matrix _root_.Polynomial

variable {F : Type*} [Field F] {n : ℕ}
local notation "Mat" => Matrix (Fin 2) (Fin 2) F

/-- An irreducible quadratic matrix with scalar power has trace zero when all
roots of unity of the given order are rational. -/
theorem kpQuadraticScalarPower_trace [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    {S : Mat} (hir : Irreducible S.charpoly) {x : Fˣ} (hs : S ^ n = algebraMap F _ x) :
    S.trace = 0 := by
  let : Fact (Irreducible S.charpoly) := ⟨hir⟩
  let E := AdjoinRoot S.charpoly
  let α : E := AdjoinRoot.root S.charpoly
  let β := algebraMap F E S.trace - α
  have hα : aeval α S.charpoly = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have hβ : aeval β S.charpoly = 0 := by
    simp only [β, Matrix.charpoly_fin_two, map_add, map_sub, map_mul, map_pow, aeval_C,
      aeval_X] at hα ⊢
    linear_combination hα
  have hpow (z : E) (hz : aeval z S.charpoly = 0) : z ^ n = algebraMap F E x := by
    have hzero : aeval S (X ^ n - C (x : F)) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, hs, sub_self]
    obtain ⟨q, hq⟩ := hir.prime.dvd_of_dvd_pow
      (BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero S _ hzero)
    have he : aeval z (X ^ n - C (x : F)) = 0 := by rw [hq, map_mul, hz, zero_mul]
    simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using he
  have hu : (β / α) ^ n = 1 := by
    rw [div_pow, hpow α hα, hpow β hβ, div_self ((map_ne_zero_iff _ (algebraMap F E).injective).mpr
      x.ne_zero)]
  obtain ⟨ζ, hζ⟩ := hζ
  obtain ⟨i, _, hi⟩ := (((mem_primitiveRoots (NeZero.pos n)).mp hζ).map_of_injective
    (algebraMap F E).injective).eq_pow_of_pow_eq_one hu
  have ha : α ≠ 0 := by
    intro h
    have ht := hpow α hα
    rw [h, zero_pow (NeZero.ne n)] at ht
    exact x.ne_zero ((algebraMap F E).injective (by rw [map_zero, ht]))
  have he : algebraMap F E S.trace = algebraMap F E (ζ ^ i + 1) * α := by
    rw [map_add, map_one, map_pow, hi, add_mul, div_mul_cancel₀ _ ha, one_mul, sub_add_cancel]
  by_cases hz : ζ ^ i + 1 = 0
  · exact (algebraMap F E).injective (by rw [he, hz, map_zero, zero_mul])
  have ha' : algebraMap F E (S.trace / (ζ ^ i + 1)) = α := by
    rw [map_div₀, he, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hz)]
  apply False.elim
  apply hir.not_isRoot_of_natDegree_ne_one (by simp [Matrix.charpoly_natDegree_eq_dim])
    (x := S.trace / (ζ ^ i + 1))
  rw [← ha', aeval_algebraMap_apply] at hα
  exact (algebraMap F E).injective (hα.trans (map_zero _).symm)

private theorem adjugate_of_trace_zero {A : Mat} (h : A.trace = 0) : A.adjugate = -A := by
  rw [Matrix.trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> linear_combination h

/-- A traceless invertible matrix pairs nontrivially under the trace pairing with
every commuting irreducible quadratic matrix in characteristic different from two. -/
def KPQuadraticTorsionTrace (F : Type*) [Field F] : Prop :=
  (2 : F) ≠ 0 → ∀ A B : Matrix (Fin 2) (Fin 2) F, A.det ≠ 0 → A.trace = 0 →
    Commute A B → Irreducible B.charpoly → (A * B).trace ≠ 0

theorem kpQuadraticTorsionTrace : KPQuadraticTorsionTrace F := by
  intro h₂ A B hdet ht hc hir h
  have he := adjugate_of_trace_zero h
  rw [Matrix.adjugate_mul_distrib, adjugate_of_trace_zero ht, mul_neg, neg_inj, hc.eq] at he
  have hb : B.adjugate = B := by
    have hh := congrArg (· * A⁻¹) he
    simpa only [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), mul_one] using hh
  have hoff (x : F) (hx : -x = x) : x = 0 := by
    apply (mul_eq_zero.mp (show (2 : F) * x = 0 by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact hx)).resolve_left h₂
  have hdiag : B = Matrix.scalar (Fin 2) (B 0 0) := by
    ext i j
    have hij := congrFun (congrFun hb i) j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.scalar_apply] at hij ⊢
    all_goals first | exact hoff _ hij | exact hij.symm
  apply hir.not_isRoot_of_natDegree_ne_one (by simp [Matrix.charpoly_natDegree_eq_dim]) (x := B 0 0)
  rw [IsRoot, Matrix.eval_charpoly, ← hdiag, sub_self, Matrix.det_zero]

end Langlands.KazhdanPatterson
