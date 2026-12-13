import Langlands.Covering.KazhdanPatterson.KPSphericalAverageBase

/-! # Lattice character parameters for the normalized spherical vector -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.CartanQuotient GeneralLinear.CartanQuotient.CellCount
  GeneralLinear.IwasawaCartan Conductor Multiplicative Finset

variable {m : ℕ}
local notation "L" => Fin (m + 1) → ℤ
local notation "B" => Multiplicative (Fin (m + 1) → ℤ)
local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ

/-- The coroot with nonzero entries at `i` and `j` for `i ≠ j`. -/
def latticeRoot (i j : Fin (m+1)) : B := ofAdd (Pi.single i 1 + Pi.single j (-1))

/-- Swap the two coordinates on the exponent lattice. -/
def latticeSwap (i j : Fin (m+1)) : B →* B where
  toFun b := ofAdd (toAdd b ∘ Equiv.swap i j)
  map_mul' _ _ := rfl
  map_one' := rfl

lemma latticeSwap_one (i j : Fin (m+1)) : latticeSwap i j (ofAdd 1) = ofAdd 1 := rfl

lemma degree_single (i : Fin (m+1)) (a : ℤ) :
    degree (Pi.single i a) = (m - 2 * (i.val : ℤ)) * a := by
  have h (b : L) : ∑ k, tailSum b k = ∑ l : Fin (m+1), ((l.val : ℤ) + 1) * b l := by
    simp only [tailSum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_ge_eq_Iic, Fin.card_Iic]
    push_cast
    ring
  rw [degree_eq, h]
  simp [Pi.single_apply, mul_ite]
  ring

lemma degree_root {i j : Fin (m+1)} (h : i.val + 1 = j.val) :
    degree (toAdd (latticeRoot i j)) = 2 := by
  simp only [latticeRoot, toAdd_ofAdd, degree_add, degree_single]
  omega

lemma degree_swap {i j : Fin (m+1)} (h : i.val + 1 = j.val) (b : B) :
    degree (toAdd (latticeSwap i j b)) = degree (toAdd b) + 2 * (toAdd b j - toAdd b i) := by
  have hij : i ≠ j := by omega
  have he : toAdd (latticeSwap i j b) = toAdd b + Pi.single i (toAdd b j - toAdd b i) +
      Pi.single j (toAdd b i - toAdd b j) := by
    change toAdd b ∘ Equiv.swap i j = _
    ext l
    by_cases hli : l = i
    · subst l; simp [hij]
    by_cases hlj : l = j
    · subst l; simp [hij.symm]
    simp [Equiv.swap_apply_of_ne_of_ne hli hlj, hli, hlj]
  rw [he, degree_add, degree_add, degree_single, degree_single, ← h]
  push_cast
  ring

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E C : Type*} [Group E] [Group C] (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
local notation "q" => LocalField.residueCardinality F

/-- The half modulus of the lifted power lattice, as a complex character. -/
def latticeModulus : X where
  toFun b := Units.mk0 ((Real.sqrt (q : ℝ) : ℂ) ^ (-(M.n : ℤ) * degree (toAdd b))) (by
    have hq : (0 : ℝ) < q := residueCardinality_pos
    exact zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))
  map_one' := by ext; simp [degree]
  map_mul' a b := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, toAdd_mul, degree_add, mul_add, zpow_add₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (show (0 : ℝ) < q from residueCardinality_pos)).ne')]

lemma latticeModulus_one : M.latticeModulus (ofAdd 1) = 1 := by
  apply Units.ext
  simp [latticeModulus, degree]

lemma latticeModulus_apply (b : B) : (M.latticeModulus b : ℂ) =
    (Real.sqrt (q : ℝ) : ℂ) ^ (-(M.n : ℤ) * degree (toAdd b)) := rfl

lemma latticeModulus_root {i j : Fin (m+1)} (h : i.val + 1 = j.val) :
    (M.latticeModulus (latticeRoot i j) : ℂ) = ((q : ℂ) ^ M.n)⁻¹ := by
  have hq : (0 : ℝ) < q := residueCardinality_pos
  rw [latticeModulus_apply, degree_root h, mul_comm, zpow_mul, zpow_ofNat, ← Complex.ofReal_pow,
    Real.sq_sqrt hq.le, zpow_neg, zpow_natCast, Complex.ofReal_natCast]

lemma latticeModulus_swap {i j : Fin (m+1)} (h : i.val + 1 = j.val) (b : B) :
    (M.latticeModulus (latticeSwap i j b) : ℂ) =
      (M.latticeModulus b : ℂ) * (q : ℂ) ^ ((M.n : ℤ) * (toAdd b i - toAdd b j)) := by
  have hq : (0 : ℝ) < q := residueCardinality_pos
  rw [latticeModulus_apply, latticeModulus_apply, degree_swap h, mul_add,
    zpow_add₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'),
    show -(M.n : ℤ) * (2 * (toAdd b j - toAdd b i)) = 2 * (M.n * (toAdd b i - toAdd b j)) by ring]
  congr 1
  rw [zpow_mul, zpow_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt hq.le, Complex.ofReal_natCast]

lemma latticeModulus_dominant (ho : FML.ord F (M.ϖ : F) = 1) (b : SphericalDominantExponents m) :
    (M.latticeModulus (ofAdd b.val) : ℂ) = M.cartanFactor b := by
  have hq : (0 : ℝ) < q := residueCardinality_pos
  have hm : 0 ≤ kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ b.val) ^ M.n) := by
    unfold kpDiagonalHalfModulus
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split <;> positivity
  rw [latticeModulus_apply, toAdd_ofAdd, cartanFactor, ← Complex.ofReal_zpow]
  apply congrArg Complex.ofReal
  apply (sq_eq_sq₀ (by positivity) hm).mp
  rw [kpDiagonalHalfModulus_sq_pow ho, ← zpow_ofNat, ← zpow_mul, mul_comm _ (2 : ℤ),
    zpow_mul, zpow_ofNat, Real.sq_sqrt hq.le, neg_mul, zpow_neg,
    ← Int.toNat_of_nonneg (degree_nonneg b.val b.property.1), ← Nat.cast_mul, zpow_natCast,
    Int.toNat_natCast]

lemma congruenceAverage_one_mul_modulus (ho : FML.ord F (M.ϖ : F) = 1)
    (b : SphericalDominantExponents m) (z : X) (hz : z (ofAdd 1) = M.χ M.tC)
    (U : Subgroup (integralSubgroup (ValuativeRel.valuation F).integer m)) [U.FiniteIndex] :
    M.congruenceAverage b (z * M.latticeModulus) U 1 = (z (ofAdd b.val) : ℂ) := by
  have he : (z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
    rw [MonoidHom.mul_apply, latticeModulus_one, mul_one, hz]
  rw [congruenceAverage_one M b _ he, MonoidHom.mul_apply, Units.val_mul,
    latticeModulus_dominant M ho b, mul_div_cancel_right₀ _ (M.cartanFactor_ne_zero b)]

end Langlands.KazhdanPatterson.CoverSphericalModel
