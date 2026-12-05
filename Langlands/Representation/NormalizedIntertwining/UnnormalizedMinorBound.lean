import Langlands.Representation.Whittaker.Iwasawa
import Langlands.BaseChange.GeneralLinearSchwartzWeightsCartan
import Langlands.Group.GL.UpperBruhatCells
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement
import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Representation.Conductor.OrderedUnramifiedProductComparison

/-!
# Entries of lower unipotent matrices and the Iwasawa torus

For a lower unipotent `g = u ϖ^λ k` (Iwasawa decomposition), the entries of row `i` are bounded
by `∏_{a ≥ i} |ϖ^{λ_a}|`, a minor bound. See the paired Markdown.
-/

noncomputable section

open Matrix
open scoped NNReal
open Langlands.GroupScheme.GeneralLinear Langlands.Conductor

namespace Langlands.GeneralLinear.IwasawaMinor

universe u

section Rows

variable {m : ℕ}

/-- The indices `i, i + 1, …, m` of `Fin (m + 1)`, enumerated increasingly. -/
def tailRows (i : Fin (m + 1)) (r : Fin (m + 1 - i.val)) : Fin (m + 1) :=
  ⟨i.val + r.val, by have := r.isLt; omega⟩

theorem tailRows_val (i : Fin (m + 1)) (r : Fin (m + 1 - i.val)) :
    (tailRows i r).val = i.val + r.val :=
  rfl

theorem tailRows_strictMono (i : Fin (m + 1)) : StrictMono (tailRows i) := by
  intro r s h
  change i.val + r.val < i.val + s.val
  have : r.val < s.val := h
  omega

theorem tailRows_injective (i : Fin (m + 1)) : Function.Injective (tailRows i) :=
  (tailRows_strictMono i).injective

theorem le_tailRows (i : Fin (m + 1)) (r : Fin (m + 1 - i.val)) : i ≤ tailRows i r := by
  change i.val ≤ i.val + r.val
  omega

theorem mem_range_tailRows {i a : Fin (m + 1)} (h : i ≤ a) : a ∈ Set.range (tailRows i) := by
  have h' : i.val ≤ a.val := h
  refine ⟨⟨a.val - i.val, by have := a.isLt; omega⟩, Fin.ext ?_⟩
  change i.val + (a.val - i.val) = a.val
  omega

/-- The first index `0` of `Fin (m + 1 - i)`. -/
def tailZero (i : Fin (m + 1)) : Fin (m + 1 - i.val) :=
  ⟨0, by have := i.isLt; omega⟩

theorem tailRows_tailZero (i : Fin (m + 1)) : tailRows i (tailZero i) = i :=
  Fin.ext (by simp [tailRows, tailZero])

end Rows

section Ring

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The tail rows of `b * k`, for `b` upper triangular, only see the tail block of `b`. -/
theorem submatrix_mul_tailRows {b k : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hb : ∀ a c, c < a → b a c = 0) (i : Fin (m + 1)) {n : ℕ} (col : Fin n → Fin (m + 1)) :
    (b * k).submatrix (tailRows i) col =
      b.submatrix (tailRows i) (tailRows i) * k.submatrix (tailRows i) col := by
  ext r s
  simp only [submatrix_apply, mul_apply]
  refine (Fintype.sum_of_injective (tailRows i) (tailRows_injective i)
    (fun r' => b (tailRows i r) (tailRows i r') * k (tailRows i r') (col s))
    (fun c => b (tailRows i r) c * k c (col s)) (fun c hc => ?_) (fun _ => rfl)).symm
  have hci : c < i := by
    by_contra h
    exact hc (mem_range_tailRows (not_lt.mp h))
  change b (tailRows i r) c * k c (col s) = 0
  rw [hb _ _ (lt_of_lt_of_le hci (le_tailRows i r)), zero_mul]

/-- The minor of a lower unipotent matrix on the rows `i, …, m` and the columns
`j, i + 1, …, m` is the entry `g i j`. -/
theorem det_submatrix_update_tailRows {g : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hlow : ∀ a b : Fin (m + 1), a < b → g a b = 0) (hdiag : ∀ a, g a a = 1)
    (i j : Fin (m + 1)) :
    (g.submatrix (tailRows i) (Function.update (tailRows i) (tailZero i) j)).det = g i j := by
  rw [det_of_isLowerTriangular]
  · rw [Fintype.prod_eq_single (tailZero i)]
    · rw [submatrix_apply, Function.update_self, tailRows_tailZero]
    · intro r hr
      rw [submatrix_apply, Function.update_of_ne hr, hdiag]
  · intro r s hrs
    have hrs' : r < s := hrs
    have hs : s ≠ tailZero i := by
      intro h
      subst h
      have h0 : r.val < (tailZero i).val := hrs'
      exact absurd h0 (Nat.not_lt_zero _)
    rw [submatrix_apply, Function.update_of_ne hs]
    exact hlow _ _ ((tailRows_strictMono i) hrs')

/-- The diagonal tail minor of a lower unipotent matrix is `1`. -/
theorem det_submatrix_tailRows {g : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hlow : ∀ a b : Fin (m + 1), a < b → g a b = 0) (hdiag : ∀ a, g a a = 1)
    (i : Fin (m + 1)) : (g.submatrix (tailRows i) (tailRows i)).det = 1 := by
  rw [det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun r _ => by rw [submatrix_apply, hdiag]
  · intro r s hrs
    exact hlow _ _ ((tailRows_strictMono i) hrs)

end Ring

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

/-- The tail height `∏_{a ≥ i} |ϖ^{λ_a}|`. -/
def tailHeight (π : Fˣ) (lam : Fin (m + 1) → ℤ) (i : Fin (m + 1)) : ℝ :=
  ∏ r : Fin (m + 1 - i.val),
    LocalField.residueNormalizedAbsoluteValue F ((π ^ lam (tailRows i r) : Fˣ) : F)

theorem tailHeight_nonneg (π : Fˣ) (lam : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    0 ≤ tailHeight π lam i :=
  Finset.prod_nonneg fun _ _ => AbsoluteValue.nonneg _ _

/-- **Minor bound.** If `g = u ϖ^λ k` with `u` upper unipotent and `k` integral, every minor of
`g` on the rows `i, …, m` has absolute value at most `∏_{a ≥ i} |ϖ^{λ_a}|`. -/
theorem abs_det_tailMinor_le {g u k : GeneralLinear (m + 1) F} {π : Fˣ}
    {lam : Fin (m + 1) → ℤ} (hu : u ∈ upperUnipotent (m + 1) F)
    (hk : k ∈ integralSubgroup (ValuativeRel.valuation F).integer m)
    (hg : g = u * Iwasawa.torus π lam * k) (i : Fin (m + 1))
    (col : Fin (m + 1 - i.val) → Fin (m + 1)) :
    LocalField.residueNormalizedAbsoluteValue F
        ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) F).submatrix (tailRows i) col).det ≤
      tailHeight π lam i := by
  set b : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    ((u * Iwasawa.torus π lam : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    with hbdef
  have hb_apply : ∀ a c, b a c = (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a c *
      ((π ^ lam c : Fˣ) : F) := by
    intro a c
    rw [hbdef, Matrix.GeneralLinearGroup.coe_mul, Iwasawa.torus_val, Matrix.mul_diagonal]
  have hu' : (∀ a c : Fin (m + 1), c < a → (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a c = 0) ∧
      ∀ a : Fin (m + 1), (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a = 1 := hu
  have hb : ∀ a c, c < a → b a c = 0 := fun a c h => by rw [hb_apply, hu'.1 a c h, zero_mul]
  have hgb : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      b * (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
    rw [hg, Matrix.GeneralLinearGroup.coe_mul]
  rw [hgb, submatrix_mul_tailRows hb, det_mul, AbsoluteValue.map_mul]
  have htri : (b.submatrix (tailRows i) (tailRows i)).det =
      ∏ r, ((π ^ lam (tailRows i r) : Fˣ) : F) := by
    rw [det_of_isUpperTriangular]
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [submatrix_apply, hb_apply, hu'.2, one_mul]
    · intro r s hrs
      exact hb _ _ ((tailRows_strictMono i) hrs)
  rw [htri, AbsoluteValue.map_prod]
  have hkI : k ∈ BaseChange.integralGL F (m + 1) := by
    change k ∈ Iwasawa.integralRange (ValuativeRel.valuation F) (m + 1)
    rw [Iwasawa.integralRange_succ]
    exact hk
  have hk' : LocalField.residueNormalizedAbsoluteValue F
      ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) F).submatrix (tailRows i) col).det ≤ 1 :=
    BaseChange.abs_det_le_one fun r s => BaseChange.abs_entry_le_one hkI _ _
  calc _ ≤ (∏ r : Fin (m + 1 - i.val), LocalField.residueNormalizedAbsoluteValue F
          ((π ^ lam (tailRows i r) : Fˣ) : F)) * 1 :=
        mul_le_mul_of_nonneg_left hk' (Finset.prod_nonneg fun _ _ => AbsoluteValue.nonneg _ _)
    _ = tailHeight π lam i := mul_one _

variable {g u k : GeneralLinear (m + 1) F} {π : Fˣ} {lam : Fin (m + 1) → ℤ}

/-- For lower unipotent `g = u ϖ^λ k`, every tail height is at least one. -/
theorem one_le_tailHeight (hlow : ∀ a b : Fin (m + 1), a < b →
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b = 0)
    (hdiag : ∀ a, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a = 1)
    (hu : u ∈ upperUnipotent (m + 1) F)
    (hk : k ∈ integralSubgroup (ValuativeRel.valuation F).integer m)
    (hg : g = u * Iwasawa.torus π lam * k) (i : Fin (m + 1)) : 1 ≤ tailHeight π lam i := by
  have h := abs_det_tailMinor_le hu hk hg i (tailRows i)
  rwa [det_submatrix_tailRows hlow hdiag, AbsoluteValue.map_one] at h

/-- **Entry bound.** For lower unipotent `g = u ϖ^λ k`, `|g i j| ≤ ∏_{a ≥ i} |ϖ^{λ_a}|`. -/
theorem abs_apply_le_tailHeight (hlow : ∀ a b : Fin (m + 1), a < b →
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b = 0)
    (hdiag : ∀ a, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a = 1)
    (hu : u ∈ upperUnipotent (m + 1) F)
    (hk : k ∈ integralSubgroup (ValuativeRel.valuation F).integer m)
    (hg : g = u * Iwasawa.torus π lam * k) (i j : Fin (m + 1)) :
    LocalField.residueNormalizedAbsoluteValue F ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i j) ≤
      tailHeight π lam i := by
  have h := abs_det_tailMinor_le hu hk hg i (Function.update (tailRows i) (tailZero i) j)
  rwa [det_submatrix_update_tailRows hlow hdiag] at h

end LocalField


/-! ### Tail sums and Abel summation -/

section TailSums

variable {m : ℕ}

/-- The tail sum `S_i(λ) = ∑_{a ≥ i} λ_a`. -/
def tailSum (lam : Fin (m + 1) → ℤ) (i : Fin (m + 1)) : ℤ :=
  ∑ r : Fin (m + 1 - i.val), lam (tailRows i r)

theorem tailSum_eq_sum_ite (lam : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    tailSum lam i = ∑ a, if i ≤ a then lam a else 0 := by
  unfold tailSum
  refine Fintype.sum_of_injective (tailRows i) (tailRows_injective i) _ _ (fun a ha => ?_)
    (fun r => ?_)
  · exact ite_eq_right (fun h => ha (mem_range_tailRows h))
  · exact (ite_eq_left (le_tailRows i r)).symm

theorem tailSum_add (lam lam' : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    tailSum (lam + lam') i = tailSum lam i + tailSum lam' i := by
  simp only [tailSum, Pi.add_apply, Finset.sum_add_distrib]

theorem tailSum_zero (i : Fin (m + 1)) : tailSum (0 : Fin (m + 1) → ℤ) i = 0 := by
  simp only [tailSum, Pi.zero_apply, Finset.sum_const_zero]

variable {G : Type*} [CommGroup G]

/-- `w` read on `ℕ` with a shift: `0 ↦ 1`, `n + 1 ↦ w n` (and `1` beyond the range). -/
def shifted (w : Fin (m + 1) → G) : ℕ → G
  | 0 => 1
  | n + 1 => if h : n < m + 1 then w ⟨n, h⟩ else 1

/-- The increments `w_i / w_{i - 1}` of `w`, with `w_{-1} = 1`. -/
def increment (w : Fin (m + 1) → G) (i : Fin (m + 1)) : G :=
  shifted w (i.val + 1) / shifted w i.val

/-- Telescoping: the increments up to `a` multiply to `w_a`. -/
theorem prod_increment_le (w : Fin (m + 1) → G) (a : Fin (m + 1)) :
    ∏ i, (if i ≤ a then increment w i else 1) = w a := by
  have h : ∏ i : Fin (m + 1), (if i ≤ a then increment w i else 1) =
      ∏ i ∈ Finset.range (m + 1),
        (if i ≤ a.val then shifted w (i + 1) / shifted w i else 1) :=
    Fin.prod_univ_eq_prod_range (fun i => if i ≤ a.val then shifted w (i + 1) / shifted w i else 1)
      (m + 1)
  rw [h, ← Finset.prod_filter]
  have hf : (Finset.range (m + 1)).filter (fun i => i ≤ a.val) = Finset.range (a.val + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := a.isLt
    omega
  rw [hf, Finset.prod_range_div]
  simp [shifted, a.isLt]

/-- Telescoping between two indices: `∏_{i < k ≤ j} (w_k / w_{k-1}) = w_j / w_i`. -/
theorem prod_increment_Ioc (w : Fin (m + 1) → G) {i j : Fin (m + 1)} (hij : i ≤ j) :
    ∏ k, (if i < k ∧ k ≤ j then increment w k else 1) = w j / w i := by
  rw [← prod_increment_le w j, ← prod_increment_le w i, eq_div_iff_mul_eq',
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hkj : k ≤ j
  · by_cases hki : k ≤ i
    · rw [ite_eq_left hki, ite_eq_right (fun h => absurd h.1 (not_lt.mpr hki)), ite_eq_left hkj,
        one_mul]
    · rw [ite_eq_right hki, ite_eq_left ⟨not_le.mp hki, hkj⟩, ite_eq_left hkj, mul_one]
  · rw [ite_eq_right hkj, ite_eq_right (fun h => hkj h.2),
      ite_eq_right (fun h => hkj (h.trans hij)), one_mul]

/-- **Abel summation.** `∏_a w_a ^ λ_a = ∏_i (w_i / w_{i-1}) ^ S_i(λ)`. -/
theorem prod_zpow_eq_prod_increment_zpow_tailSum (w : Fin (m + 1) → G)
    (lam : Fin (m + 1) → ℤ) :
    ∏ a, w a ^ lam a = ∏ i, increment w i ^ tailSum lam i := by
  have h1 : ∀ i, increment w i ^ tailSum lam i =
      ∏ a, (if i ≤ a then increment w i ^ lam a else 1) := by
    intro i
    rw [tailSum_eq_sum_ite, ← Langlands.Conductor.OrderedUnramifiedProductComparison.prod_zpow_eq_zpow_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← prod_increment_le w a, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

end TailSums

/-! ### The spherical comparison character -/

section Spherical

open PositiveSpherical

variable {m : ℕ}

/-- The exponent character `λ ↦ ∏_i β_i ^ (-S_i(λ))`. -/
def sphericalChar (β : Fin (m + 1) → ℝ≥0ˣ) : ExponentCharacter m where
  toFun lam := ∏ i, β i ^ (-tailSum (Multiplicative.toAdd lam) i)
  map_one' := by simp [tailSum_zero]
  map_mul' lam lam' := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [toAdd_mul, tailSum_add, neg_add, _root_.zpow_add]

theorem sphericalChar_apply (β : Fin (m + 1) → ℝ≥0ˣ) (lam : Fin (m + 1) → ℤ) :
    sphericalChar β (Multiplicative.ofAdd lam) = ∏ i, β i ^ (-tailSum lam i) :=
  rfl

theorem sum_ite_le_single (k i : Fin (m + 1)) :
    ∑ a, (if k ≤ a then (Pi.single i (1 : ℤ) : Fin (m + 1) → ℤ) a else 0) =
      if k ≤ i then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem tailSum_single_sub_single {i j : Fin (m + 1)} (hij : i < j) (k : Fin (m + 1)) :
    -tailSum (Pi.single i 1 - Pi.single j 1 : Fin (m + 1) → ℤ) k =
      if i < k ∧ k ≤ j then 1 else 0 := by
  rw [tailSum_eq_sum_ite]
  have h : ∀ a : Fin (m + 1), (if k ≤ a then (Pi.single i 1 - Pi.single j 1 :
      Fin (m + 1) → ℤ) a else 0) =
      (if k ≤ a then (Pi.single i (1 : ℤ) : Fin (m + 1) → ℤ) a else 0) -
        (if k ≤ a then (Pi.single j (1 : ℤ) : Fin (m + 1) → ℤ) a else 0) := by
    intro a
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib, sum_ite_le_single,
    sum_ite_le_single]
  by_cases hk : k ≤ i
  · have hkj : k ≤ j := hk.trans hij.le
    simp [hk, hkj]
  · by_cases hkj : k ≤ j
    · have hy : i < k ∧ k ≤ j := ⟨not_le.mp hk, hkj⟩
      simp [hk, hkj, hy]
    · simp [hk, hkj]

end Spherical

/-! ### The majorant on lower unipotent matrices -/

section Majorant

open PositiveSpherical HarishChandraSchwartz

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : Fˣ}

/-- The absolute value of an integer power of a uniformizer, as a power of `q`. -/
theorem abv_uniformizer_zpow (hπ : FML.ord F (π : F) = 1) (e : ℤ) :
    LocalField.residueNormalizedAbsoluteValue F ((π ^ e : Fˣ) : F) =
      (((residueUnit F ^ (-e) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  have h := residueAbsoluteNNReal_zpow_inv hπ e
  have h' : BaseChange.residueAbsoluteNNReal F ((π ^ e : Fˣ) : F) =
      ((residueUnit F ^ (-e) : ℝ≥0ˣ) : ℝ≥0) := by
    rw [_root_.zpow_neg, Units.val_inv_eq_inv_val, ← h, inv_inv]
  exact congrArg (fun x : ℝ≥0 => (x : ℝ)) h'

/-- The tail height is `q ^ (-S_i(λ))`. -/
theorem tailHeight_eq (hπ : FML.ord F (π : F) = 1) (lam : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    tailHeight π lam i = (((residueUnit F ^ (-tailSum lam i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  unfold tailHeight tailSum
  simp_rw [abv_uniformizer_zpow hπ]
  rw [← NNReal.coe_prod, ← Units.coe_prod, Langlands.Conductor.OrderedUnramifiedProductComparison.prod_zpow_eq_zpow_sum, Finset.sum_neg_distrib]

theorem one_lt_residueUnit : (1 : ℝ) < (((residueUnit F : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [residueUnit_val, NNReal.coe_natCast]
  exact_mod_cast LocalField.residueCardinality_gt_one F

variable {g u k : GeneralLinear (m + 1) F} {lam : Fin (m + 1) → ℤ}

/-- For lower unipotent `g = u ϖ^λ k`, every tail sum `S_i(λ)` is nonpositive. -/
theorem tailSum_nonpos (hπ : FML.ord F (π : F) = 1)
    (hlow : ∀ a b : Fin (m + 1), a < b → (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b = 0)
    (hdiag : ∀ a, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a = 1)
    (hu : u ∈ upperUnipotent (m + 1) F)
    (hk : k ∈ integralSubgroup (ValuativeRel.valuation F).integer m)
    (hg : g = u * Iwasawa.torus π lam * k) (i : Fin (m + 1)) : tailSum lam i ≤ 0 := by
  have h := one_le_tailHeight hlow hdiag hu hk hg i
  rw [tailHeight_eq hπ] at h
  by_contra hpos
  have hlt : (((residueUnit F ^ (-tailSum lam i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) < 1 := by
    rw [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]
    exact zpow_lt_one_of_neg₀ one_lt_residueUnit (by omega)
  exact absurd h (not_le.mpr hlt)

/-- **Norm bound.** For lower unipotent `g = u ϖ^λ k`, the residue-normalized `GL` norm of `g`
is at most `(∏_i ∏_{a ≥ i} |ϖ^{λ_a}|) ^ (m + 1)`. -/
theorem glNorm_le_prod_tailHeight
    (hlow : ∀ a b : Fin (m + 1), a < b → (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b = 0)
    (hdiag : ∀ a, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a = 1)
    (hu : u ∈ upperUnipotent (m + 1) F)
    (hk : k ∈ integralSubgroup (ValuativeRel.valuation F).integer m)
    (hg : g = u * Iwasawa.torus π lam * k) :
    (letI := (LocalField.residueNormalizedAbsoluteValue F).toNormedField; glNorm g) ≤ (∏ i, tailHeight π lam i) ^ (m + 1) := by
  let := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
  let : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (LocalField.residueNormalizedAbsoluteValue_add_le_max F)
  have hH1 : ∀ i, 1 ≤ tailHeight π lam i := one_le_tailHeight hlow hdiag hu hk hg
  have hP1 : 1 ≤ ∏ i, tailHeight π lam i := Finset.one_le_prod₀ fun i _ => hH1 i
  have hle : ∀ a, tailHeight π lam a ≤ ∏ i, tailHeight π lam i := by
    intro a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    exact le_mul_of_one_le_right (tailHeight_nonneg π lam a)
      (Finset.one_le_prod₀ fun i _ => hH1 i)
  have hoff : offIdentityNorm g ≤ ∏ i, tailHeight π lam i := by
    refine entryNorm_le fun a b => ?_
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [Matrix.sub_apply, hlow a b hab, Matrix.one_apply_ne hab.ne, sub_zero, norm_zero]
      exact zero_le_one.trans hP1
    · rw [Matrix.sub_apply, hdiag, Matrix.one_apply_eq, sub_self, norm_zero]
      exact zero_le_one.trans hP1
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero]
      exact (abs_apply_le_tailHeight hlow hdiag hu hk hg a b).trans (hle a)
  let e : Fin (m + 1) → ℤ := fun a => -(a.val : ℤ)
  have hmem : g ∈ blockUnipotentSubgroup F (-e) := by
    intro a b hab
    have hab' : a.val ≤ b.val := by
      simpa [e] using hab
    rcases (Nat.lt_or_eq_of_le hab') with h | h
    · rw [hlow a b h, Matrix.one_apply_ne (Fin.ne_of_lt h)]
    · have hab'' : a = b := Fin.ext h
      subst hab''
      rw [hdiag, Matrix.one_apply_eq]
  have hd : ∀ a b, e a < e b → e b - e a ≤ (m : ℤ) := by
    intro a b _
    have := a.isLt
    have := b.isLt
    simp only [e]
    omega
  calc glNorm g ≤ max 1 (offIdentityNorm g) ^ (m + 1) := glNorm_le_max_offIdentityNorm_pow hmem hd
    _ ≤ (∏ i, tailHeight π lam i) ^ (m + 1) :=
      pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hP1 hoff) _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `ω(ϖ^λ)` as a product over the coordinates. -/
theorem map_torus_eq_prod {G : Type*} [CommGroup G] (ω : (Fin (m + 1) → Fˣ) →* G)
    (lam : Fin (m + 1) → ℤ) :
    ω (fun a => π ^ lam a) = ∏ a, ω (Pi.mulSingle a π) ^ lam a := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle (fun a => π ^ lam a)]
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← map_zpow]
  congr 1
  exact (map_zpow (MonoidHom.mulSingle (fun _ => Fˣ) a) π (lam a))

/-- **The spherical majorant.** Let `g = u ϖ^λ k` be lower unipotent and `ω` a positive
character of the diagonal torus. If `(ω(ϖ_i)/ω(ϖ_{i-1}))⁻¹ q^E ≤ β_i` for all `i`, then
`ω(ϖ^λ) (∏_i ∏_{a ≥ i} |ϖ^{λ_a}|)^E` is at most the comparison character at `λ`. -/
theorem map_torus_mul_prod_tailHeight_le (hπ : FML.ord F (π : F) = 1)
    (hlow : ∀ a b : Fin (m + 1), a < b → (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b = 0)
    (hdiag : ∀ a, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a = 1)
    (hu : u ∈ upperUnipotent (m + 1) F)
    (hk : k ∈ integralSubgroup (ValuativeRel.valuation F).integer m)
    (hg : g = u * Iwasawa.torus π lam * k)
    (ω : (Fin (m + 1) → Fˣ) →* ℝ≥0ˣ) (E : ℕ) (β : Fin (m + 1) → ℝ≥0ˣ)
    (hβ : ∀ i, (((increment (fun a => ω (Pi.mulSingle a π)) i)⁻¹ * residueUnit F ^ E :
      ℝ≥0ˣ) : ℝ≥0) ≤ (β i : ℝ≥0)) :
    (((ω (fun a => π ^ lam a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) * (∏ i, tailHeight π lam i) ^ E ≤
      (((sphericalChar β (Multiplicative.ofAdd lam) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  set w : Fin (m + 1) → ℝ≥0ˣ := fun a => ω (Pi.mulSingle a π) with hw
  have hS : ∀ i, tailSum lam i ≤ 0 := tailSum_nonpos hπ hlow hdiag hu hk hg
  have hprod : (∏ i, tailHeight π lam i) ^ E =
      ((((∏ i, residueUnit F ^ (-tailSum lam i)) ^ E : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
    simp_rw [tailHeight_eq hπ]
    rw [← NNReal.coe_prod, ← Units.coe_prod, ← NNReal.coe_pow, ← Units.val_pow_eq_pow_val]
  have hkey : ω (fun a => π ^ lam a) * (∏ i, residueUnit F ^ (-tailSum lam i)) ^ E =
      ∏ i, ((increment w i)⁻¹ * residueUnit F ^ E) ^ (-tailSum lam i) := by
    rw [map_torus_eq_prod, prod_zpow_eq_prod_increment_zpow_tailSum, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [_root_.mul_zpow, _root_.inv_zpow', neg_neg, ← _root_.zpow_natCast,
      ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm (E : ℤ)]
  rw [hprod, ← NNReal.coe_mul, ← Units.val_mul, hkey, sphericalChar_apply, NNReal.coe_le_coe,
    Units.coe_prod, Units.coe_prod]
  refine Finset.prod_le_prod fun i _ => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, -tailSum lam i = n := ⟨(-tailSum lam i).toNat, by
    have := hS i
    omega⟩
  rw [hn, _root_.zpow_natCast, _root_.zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
  exact pow_le_pow_left₀ (by positivity) (hβ i) n

end Majorant

/-! ### Invariance of the spherical function under diagonal units -/

section SphericalInvariance

open PositiveSpherical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : Fˣ}

/-- The Iwasawa exponent is invariant under left multiplication by diagonal units of valuation
one. -/
theorem iwasawaExponent_diagonalUnits_mul (hπ : FML.ord F (π : F) = 1)
    {d : Fin (m + 1) → Fˣ} (hd : ∀ i, ValuativeRel.valuation F (d i : F) = 1)
    (y : GeneralLinear (m + 1) F) :
    iwasawaExponent hπ (Iwasawa.diagonalUnits d * y) = iwasawaExponent hπ y := by
  let hϖ := isUniformizingElement_of_ord_eq_one hπ
  obtain ⟨u, hu, k, hk, hy⟩ := Iwasawa.exists_eq_exponent hϖ y
  change Iwasawa.exponent hϖ _ = Iwasawa.exponent hϖ y
  generalize hlam : Iwasawa.exponent hϖ y = lam at hy ⊢
  have hc : Iwasawa.diagonalUnits d * Iwasawa.torus π lam =
      Iwasawa.torus π lam * Iwasawa.diagonalUnits d := by
    unfold Iwasawa.torus
    rw [← map_mul, ← map_mul, mul_comm]
  apply Iwasawa.exponent_eq hϖ (diagonalUnits_conj_mem_upperUnipotent d hu)
    (mul_mem (diagonalUnits_mem_maximalCompact hd) hk)
  rw [hy]
  calc Iwasawa.diagonalUnits d * (u * Iwasawa.torus π lam * k) =
        Iwasawa.diagonalUnits d * u * (Iwasawa.diagonalUnits d)⁻¹ *
          (Iwasawa.diagonalUnits d * Iwasawa.torus π lam) * k := by group
    _ = Iwasawa.diagonalUnits d * u * (Iwasawa.diagonalUnits d)⁻¹ *
          (Iwasawa.torus π lam * Iwasawa.diagonalUnits d) * k := by rw [hc]
    _ = _ := by group

/-- The spherical function is invariant under left multiplication by diagonal units of
valuation one. -/
theorem spherical_diagonalUnits_mul (hπ : FML.ord F (π : F) = 1) (χ : ExponentCharacter m)
    {d : Fin (m + 1) → Fˣ} (hd : ∀ i, ValuativeRel.valuation F (d i : F) = 1)
    (y : GeneralLinear (m + 1) F) :
    spherical hπ χ (Iwasawa.diagonalUnits d * y) = spherical hπ χ y := by
  unfold spherical
  rw [iwasawaExponent_diagonalUnits_mul hπ hd]

/-- The root value of the comparison character. -/
theorem rootValue_sphericalChar (β : Fin (m + 1) → ℝ≥0ˣ) {i j : Fin (m + 1)} (hij : i < j) :
    rootValue F (sphericalChar β) i j =
      (∏ k, if i < k ∧ k ≤ j then β k else 1) * residueUnit F ^ ((j.val : ℤ) - (i.val : ℤ)) := by
  unfold rootValue
  rw [sphericalChar_apply]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [tailSum_single_sub_single hij]
  split_ifs <;> simp

end SphericalInvariance

end Langlands.GeneralLinear.IwasawaMinor
