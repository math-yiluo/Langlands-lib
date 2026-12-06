import Langlands.Group.GL.IwasawaSphericalFunction
import Langlands.Group.GL.CartanQuotientDefinitions
import Langlands.Representation.RankinSelberg.FiniteCauchyBinet
import Langlands.BaseChange.GeneralLinearSchwartzWeightsCartan
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-!
# Iwasawa exponents on Cartan cells of `GL_n`

For `g = k₁ ϖ^λ k₂` with `k₁, k₂ ∈ GL_n(𝒪)` and `λ` decreasing, the Iwasawa exponent `μ` of
`g = u ϖ^μ k` satisfies `∑_{a ≥ i} λ_a ≤ ∑_{a ≥ i} μ_a` for every `i`, with equality for `i = 0`,
and these fixed-order tail inequalities with the equal total give
`∑_{i<j} (μ_i - μ_j) ≤ ∑_{i<j} (λ_i - λ_j)`. This degree inequality is a consequence of the
`GL_n` analogue of Kostant's convexity theorem. See the paired Markdown.
-/

noncomputable section

open Matrix Finset
open scoped BigOperators

namespace Langlands.GeneralLinear.IwasawaCartan

open Iwasawa Conductor PositiveSpherical

universe u

/-! ### Tail indices and tail sums -/

section Tails

variable {m : ℕ}

/-- The indices `i, i + 1, …, m` of `Fin (m + 1)`, enumerated increasingly. -/
def tailIndex (i : Fin (m + 1)) (r : Fin (m + 1 - i.val)) : Fin (m + 1) :=
  ⟨i.val + r.val, by have := r.isLt; omega⟩

theorem tailIndex_strictMono (i : Fin (m + 1)) : StrictMono (tailIndex i) := by
  intro r s h
  change i.val + r.val < i.val + s.val
  have : r.val < s.val := h
  omega

theorem tailIndex_injective (i : Fin (m + 1)) : Function.Injective (tailIndex i) :=
  (tailIndex_strictMono i).injective

theorem le_tailIndex (i : Fin (m + 1)) (r : Fin (m + 1 - i.val)) : i ≤ tailIndex i r := by
  change i.val ≤ i.val + r.val
  omega

theorem mem_range_tailIndex {i a : Fin (m + 1)} (h : i ≤ a) : a ∈ Set.range (tailIndex i) := by
  have h' : i.val ≤ a.val := h
  refine ⟨⟨a.val - i.val, by have := a.isLt; omega⟩, Fin.ext ?_⟩
  change i.val + (a.val - i.val) = a.val
  omega

/-- The tail sum `∑_{a ≥ i} λ_a`. -/
def tailSum (lam : Fin (m + 1) → ℤ) (i : Fin (m + 1)) : ℤ :=
  ∑ a ∈ univ.filter (fun a => i ≤ a), lam a

theorem sum_tailIndex (lam : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    ∑ r, lam (tailIndex i r) = tailSum lam i := by
  rw [tailSum, Finset.sum_filter]
  refine Fintype.sum_of_injective (tailIndex i) (tailIndex_injective i) _ _ (fun a ha => ?_)
    (fun r => ?_)
  · exact ite_eq_right (fun h => ha (mem_range_tailIndex h))
  · exact (ite_eq_left (le_tailIndex i r)).symm

/-- For a decreasing tuple, the sum over any `m + 1 - i` distinct indices is at least the sum
over the last `m + 1 - i` indices. -/
theorem tailSum_le_sum_embedding {lam : Fin (m + 1) → ℤ} (hlam : Antitone lam) (i : Fin (m + 1))
    (f : Fin (m + 1 - i.val) ↪ Fin (m + 1)) : tailSum lam i ≤ ∑ r, lam (f r) := by
  classical
  set S : Finset (Fin (m + 1)) := univ.map f with hSdef
  set T : Finset (Fin (m + 1)) := univ.filter (fun a => i ≤ a) with hTdef
  have hS : ∑ r, lam (f r) = ∑ a ∈ S, lam a := by rw [hSdef, Finset.sum_map]
  have hScard : S.card = m + 1 - i.val := by simp [hSdef]
  have hTcard : T.card = m + 1 - i.val := by
    rw [hTdef, Finset.filter_le_eq_Ici, Fin.card_Ici]
  rw [hS, tailSum, ← hTdef, ← Finset.sum_inter_add_sum_sdiff T S,
    ← Finset.sum_inter_add_sum_sdiff S T, Finset.inter_comm S T]
  refine add_le_add le_rfl (?_ : ∑ a ∈ T \ S, lam a ≤ ∑ a ∈ S \ T, lam a)
  have hcard : (T \ S).card = (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h2
    omega
  calc ∑ a ∈ T \ S, lam a ≤ (T \ S).card • lam i :=
        Finset.sum_le_card_nsmul _ _ _ fun a ha => by
          have haT := (Finset.mem_sdiff.mp ha).1
          rw [hTdef, Finset.mem_filter] at haT
          exact hlam haT.2
    _ = (S \ T).card • lam i := by rw [hcard]
    _ ≤ ∑ a ∈ S \ T, lam a :=
        Finset.card_nsmul_le_sum _ _ _ fun a ha => by
          have haT := (Finset.mem_sdiff.mp ha).2
          rw [hTdef, Finset.mem_filter] at haT
          exact hlam (le_of_lt (not_le.mp fun h => haT ⟨Finset.mem_univ _, h⟩))

/-- `∑_{i<j} (λ_i - λ_j) = (m + 2) ∑_a λ_a - 2 ∑_i ∑_{a ≥ i} λ_a` on `Fin (m + 1)`. -/
theorem degree_eq (lam : Fin (m + 1) → ℤ) :
    CartanQuotient.degree lam = ((m : ℤ) + 2) * ∑ a, lam a - 2 * ∑ i, tailSum lam i := by
  classical
  have h1 : ∑ i, tailSum lam i = ∑ a : Fin (m + 1), ((a.val : ℤ) + 1) * lam a := by
    simp only [tailSum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_ge_eq_Iic,
      Fin.card_Iic]
    push_cast
    ring
  have h3 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j), lam j =
      ∑ j : Fin (m + 1), (j.val : ℤ) * lam j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_gt_eq_Iio,
      Fin.card_Iio]
  have h4 : ∀ i : Fin (m + 1), (((univ.filter (fun j => i < j)).card : ℕ) : ℤ) =
      (m : ℤ) - ((i : ℕ) : ℤ) := by
    intro i
    rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
    have := i.isLt
    omega
  have h2 : CartanQuotient.degree lam = ∑ a : Fin (m + 1), ((m : ℤ) - 2 * (a.val : ℤ)) * lam a := by
    unfold CartanQuotient.degree
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h3]
    simp_rw [h4]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [h2, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end Tails

/-! ### Minors -/

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

theorem prod_zpow_eq_zpow_sum {q : ℝ} (hq : q ≠ 0) {ι : Type*} (s : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ s, q ^ e i = q ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih => rw [Finset.prod_insert hy, Finset.sum_insert hy, ih, zpow_add₀ hq]

theorem residueCardinality_pos : (0 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
  exact_mod_cast (LocalField.residueCardinality_gt_one F).trans' zero_lt_one

/-- The absolute value of an integer power of a uniformizer, as a power of `q`. -/
theorem abv_uniformizer_zpow {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (e : ℤ) :
    LocalField.residueNormalizedAbsoluteValue F ((π ^ e : Fˣ) : F) =
      (LocalField.residueCardinality F : ℝ) ^ (-e) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀,
    LocalField.residueNormalizedAbsoluteValue_of_ord_eq F (n := 1) (by rw [hπ]; rfl),
    ← _root_.zpow_mul]
  congr 1
  ring

theorem abv_prod_uniformizer_zpow {π : Fˣ} (hπ : FML.ord F (π : F) = 1) {ι : Type*}
    (s : Finset ι) (e : ι → ℤ) :
    LocalField.residueNormalizedAbsoluteValue F (∏ i ∈ s, ((π ^ e i : Fˣ) : F)) =
      (LocalField.residueCardinality F : ℝ) ^ (-∑ i ∈ s, e i) := by
  rw [AbsoluteValue.map_prod]
  simp_rw [abv_uniformizer_zpow hπ]
  rw [prod_zpow_eq_zpow_sum residueCardinality_pos.ne', Finset.sum_neg_distrib]

/-- **Cartan minor bound.** If `A` and `C` have integral entries and `λ` is decreasing, every
minor of `A ϖ^λ C` of size `m + 1 - i` has absolute value at most `q ^ (-∑_{a ≥ i} λ_a)`. -/
theorem abv_det_submatrix_le {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    {A C : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hA : ∀ a b, LocalField.residueNormalizedAbsoluteValue F (A a b) ≤ 1)
    (hC : ∀ a b, LocalField.residueNormalizedAbsoluteValue F (C a b) ≤ 1)
    {lam : Fin (m + 1) → ℤ} (hlam : Antitone lam) (i : Fin (m + 1))
    (rows cols : Fin (m + 1 - i.val) → Fin (m + 1)) :
    LocalField.residueNormalizedAbsoluteValue F
        ((A * diagonal (fun a => ((π ^ lam a : Fˣ) : F)) * C).submatrix rows cols).det ≤
      (LocalField.residueCardinality F : ℝ) ^ (-tailSum lam i) := by
  classical
  set D : Matrix (Fin (m + 1)) (Fin (m + 1)) F := diagonal (fun a => ((π ^ lam a : Fˣ) : F))
  have hsplit : (A * D * C).submatrix rows cols =
      A.submatrix rows id * (D * C).submatrix id cols := by
    rw [Matrix.mul_assoc]
    exact Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id
  rw [hsplit, Spherical.det_rectangular_mul_eq_sum_embeddings]
  have hq0 : (0 : ℝ) ≤ (LocalField.residueCardinality F : ℝ) ^ (-tailSum lam i) :=
    (zpow_pos residueCardinality_pos _).le
  refine BaseChange.residueNormalizedAbsoluteValue_sum_le _ _ hq0 fun f _ => ?_
  have hsub : ((D * C).submatrix id cols).submatrix f id =
      diagonal (fun r => ((π ^ lam (f r) : Fˣ) : F)) * C.submatrix f cols := by
    ext r s
    simp [D, Matrix.diagonal_mul]
  rw [hsub, det_mul, det_diagonal, AbsoluteValue.map_mul, AbsoluteValue.map_mul,
    abv_prod_uniformizer_zpow hπ]
  have hprodA : LocalField.residueNormalizedAbsoluteValue F
      (∏ r, A.submatrix rows id r (f r)) ≤ 1 := by
    rw [AbsoluteValue.map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => AbsoluteValue.nonneg _ _) fun _ _ => hA _ _
  have hdetC : LocalField.residueNormalizedAbsoluteValue F (C.submatrix f cols).det ≤ 1 :=
    BaseChange.abs_det_le_one fun _ _ => hC _ _
  have hpow : (LocalField.residueCardinality F : ℝ) ^ (-∑ r, lam (f r)) ≤
      (LocalField.residueCardinality F : ℝ) ^ (-tailSum lam i) := by
    refine zpow_le_zpow_right₀ ?_ (neg_le_neg (tailSum_le_sum_embedding hlam i f))
    exact_mod_cast (LocalField.residueCardinality_gt_one F).le
  calc _ ≤ 1 * ((LocalField.residueCardinality F : ℝ) ^ (-∑ r, lam (f r)) * 1) := by
        refine mul_le_mul hprodA (mul_le_mul_of_nonneg_left hdetC (zpow_pos
          residueCardinality_pos _).le) (by positivity) zero_le_one
    _ ≤ _ := by rw [one_mul, mul_one]; exact hpow

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The tail minors of `u ϖ^μ`, for `u` upper unipotent, are the tail products of `ϖ^μ`. -/
theorem det_submatrix_tailIndex_upper {u : GeneralLinear (m + 1) F}
    (hu : u ∈ upperUnipotent (m + 1) F) (π : Fˣ) (μ : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    (((u * torus π μ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).submatrix
        (tailIndex i) (tailIndex i)).det = ∏ r, ((π ^ μ (tailIndex i r) : Fˣ) : F) := by
  set b : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    ((u * torus π μ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    with hbdef
  have hb_apply : ∀ a c, b a c = (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a c *
      ((π ^ μ c : Fˣ) : F) := by
    intro a c
    rw [hbdef, Matrix.GeneralLinearGroup.coe_mul, torus_val, Matrix.mul_diagonal]
  have hu' : (∀ a c : Fin (m + 1), c < a → (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a c = 0) ∧
      ∀ a : Fin (m + 1), (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a = 1 := hu
  have hb : ∀ a c, c < a → b a c = 0 := fun a c h => by rw [hb_apply, hu'.1 a c h, zero_mul]
  rw [det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [submatrix_apply, hb_apply, hu'.2, one_mul]
  · intro r s hrs
    exact hb _ _ ((tailIndex_strictMono i) hrs)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The determinant of `u ϖ^μ`, for `u` upper unipotent. -/
theorem det_upper {u : GeneralLinear (m + 1) F}
    (hu : u ∈ upperUnipotent (m + 1) F) (π : Fˣ) (μ : Fin (m + 1) → ℤ) :
    ((u * torus π μ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
      ∏ a, ((π ^ μ a : Fˣ) : F) := by
  set b : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    ((u * torus π μ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    with hbdef
  have hb_apply : ∀ a c, b a c = (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a c *
      ((π ^ μ c : Fˣ) : F) := by
    intro a c
    rw [hbdef, Matrix.GeneralLinearGroup.coe_mul, torus_val, Matrix.mul_diagonal]
  have hu' : (∀ a c : Fin (m + 1), c < a → (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a c = 0) ∧
      ∀ a : Fin (m + 1), (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a = 1 := hu
  rw [det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [hb_apply, hu'.2, one_mul]
  · intro r s hrs
    rw [hb_apply, hu'.1 r s hrs, zero_mul]

theorem abv_entry_le_one {k : GeneralLinear (m + 1) F} (hk : k ∈ maximalCompact F m)
    (a b : Fin (m + 1)) :
    LocalField.residueNormalizedAbsoluteValue F ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b)
      ≤ 1 :=
  BaseChange.abs_entry_le_one (n := m + 1) hk a b

/-! ### Independence of the uniformizer -/

/-- Two elements of order one have the same valuation. -/
theorem valuation_eq_of_ord_eq_one {π π' : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hπ' : FML.ord F (π' : F) = 1) :
    ValuativeRel.valuation F (π' : F) = ValuativeRel.valuation F (π : F) := by
  let v := FML.normalizedMultiplicativeValuation F
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have key : ∀ x : Fˣ, FML.ord F (x : F) = 1 → v x = WithZero.exp (-1) := by
    intro x hx
    have hx0 : (x : F) ≠ 0 := x.ne_zero
    have h := hx
    rw [FML.ord_of_ne_zero F hx0] at h
    change ((-WithZero.log (v x) : ℤ) : WithTop ℤ) = (1 : WithTop ℤ) at h
    have hlog : WithZero.log (v x) = -1 := by
      norm_cast at h
      omega
    rw [← WithZero.exp_log (v.ne_zero_iff.mpr hx0), hlog]
  apply e.injective
  change v π' = v π
  rw [key π' hπ', key π hπ]

/-- The Iwasawa exponent does not depend on the uniformizer of order one. -/
theorem iwasawaExponent_eq_of_ord_eq_one {π π' : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hπ' : FML.ord F (π' : F) = 1) (g : GeneralLinear (m + 1) F) :
    iwasawaExponent hπ g = iwasawaExponent hπ' g := by
  obtain ⟨u, hu, k, hk, hg⟩ := exists_eq_exponent (isUniformizingElement_of_ord_eq_one hπ') g
  set μ := iwasawaExponent hπ' g with hμ
  have hg' : g = u * torus π' μ * k := hg
  let w : Fˣ := π' * π⁻¹
  have hw : ValuativeRel.valuation F (w : F) = 1 := by
    change ValuativeRel.valuation F ((π' : F) * ((π⁻¹ : Fˣ) : F)) = 1
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, valuation_eq_of_ord_eq_one hπ hπ',
      mul_inv_cancel₀]
    exact (ValuativeRel.valuation F).ne_zero_iff.mpr π.ne_zero
  have hd : diagonalUnits (fun i => w ^ μ i) ∈ maximalCompact F m :=
    diagonalUnits_mem_maximalCompact fun i => by
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hw, _root_.one_zpow]
  have htorus : torus π' μ = torus π μ * diagonalUnits (fun i => w ^ μ i) := by
    rw [torus, torus, ← map_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply, w, mul_zpow]
    rw [mul_comm (π' ^ μ i), _root_.inv_zpow, mul_inv_cancel_left]
  refine exponent_eq _ hu ((maximalCompact F m).mul_mem hd hk) ?_
  rw [hg', htorus]
  group

/-! ### The comparison -/

variable {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The Cartan matrix in matrix form. -/
theorem coe_cartan (k₁ k₂ : GeneralLinear (m + 1) F) (lam : Fin (m + 1) → ℤ) :
    ((k₁ * torus π lam * k₂ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      (k₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * diagonal (fun a => ((π ^ lam a : Fˣ) : F)) *
        (k₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, torus_val]

/-- **Tail sums.** The tail sums of the Iwasawa exponent of `k₁ ϖ^λ k₂` dominate those of the
decreasing tuple `λ`. -/
theorem tailSum_le_tailSum_iwasawaExponent {k₁ k₂ : GeneralLinear (m + 1) F}
    (hk₁ : k₁ ∈ maximalCompact F m) (hk₂ : k₂ ∈ maximalCompact F m)
    {lam : Fin (m + 1) → ℤ} (hlam : Antitone lam) (i : Fin (m + 1)) :
    tailSum lam i ≤ tailSum (iwasawaExponent hπ (k₁ * torus π lam * k₂)) i := by
  set g := k₁ * torus π lam * k₂ with hgdef
  obtain ⟨u, hu, k, hk, hg⟩ := exists_eq_exponent (isUniformizingElement_of_ord_eq_one hπ) g
  set μ := iwasawaExponent hπ g with hμ
  have hg' : g = u * torus π μ * k := hg
  have hk' : k ∈ maximalCompact F m := hk
  have hh : u * torus π μ = k₁ * torus π lam * (k₂ * k⁻¹) := by
    have : u * torus π μ = g * k⁻¹ := by
      rw [hg']
      group
    rw [this, hgdef]
    group
  have hupper := det_submatrix_tailIndex_upper hu π μ i
  have hcartan := abv_det_submatrix_le hπ (abv_entry_le_one hk₁)
    (abv_entry_le_one ((maximalCompact F m).mul_mem hk₂ ((maximalCompact F m).inv_mem hk')))
    hlam i (tailIndex i) (tailIndex i)
  rw [← coe_cartan, ← hh, hupper, abv_prod_uniformizer_zpow hπ, sum_tailIndex] at hcartan
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have := (zpow_le_zpow_iff_right₀ hq).mp hcartan
  omega

/-- **Sums.** The Iwasawa exponent of `k₁ ϖ^λ k₂` has the same sum as `λ`. -/
theorem sum_iwasawaExponent {k₁ k₂ : GeneralLinear (m + 1) F}
    (hk₁ : k₁ ∈ maximalCompact F m) (hk₂ : k₂ ∈ maximalCompact F m)
    (lam : Fin (m + 1) → ℤ) :
    ∑ a, iwasawaExponent hπ (k₁ * torus π lam * k₂) a = ∑ a, lam a := by
  set g := k₁ * torus π lam * k₂ with hgdef
  obtain ⟨u, hu, k, hk, hg⟩ := exists_eq_exponent (isUniformizingElement_of_ord_eq_one hπ) g
  set μ := iwasawaExponent hπ g with hμ
  have hg' : g = u * torus π μ * k := hg
  have hk' : k ∈ maximalCompact F m := hk
  have hh : u * torus π μ = k₁ * torus π lam * (k₂ * k⁻¹) := by
    have : u * torus π μ = g * k⁻¹ := by
      rw [hg']
      group
    rw [this, hgdef]
    group
  have hdet := congrArg (fun x : GeneralLinear (m + 1) F =>
    LocalField.residueNormalizedAbsoluteValue F
      (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det) hh
  rw [det_upper hu, abv_prod_uniformizer_zpow hπ, coe_cartan, det_mul, det_mul, det_diagonal,
    AbsoluteValue.map_mul, AbsoluteValue.map_mul, abv_prod_uniformizer_zpow hπ,
    BaseChange.abs_det_integralGL (n := m + 1) hk₁,
    BaseChange.abs_det_integralGL (n := m + 1)
      ((maximalCompact F m).mul_mem hk₂ ((maximalCompact F m).inv_mem hk')),
    one_mul, mul_one] at hdet
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have := zpow_right_injective₀ residueCardinality_pos hq.ne' hdet
  simp only [neg_inj] at this
  exact this

/-- **Kostant inequality for `GL_n`.** The Iwasawa exponent `μ` of `k₁ ϖ^λ k₂`, for integral
`k₁, k₂` and decreasing `λ`, satisfies `∑_{i<j} (μ_i - μ_j) ≤ ∑_{i<j} (λ_i - λ_j)`. -/
theorem degree_iwasawaExponent_le {k₁ k₂ : GeneralLinear (m + 1) F}
    (hk₁ : k₁ ∈ maximalCompact F m) (hk₂ : k₂ ∈ maximalCompact F m)
    {lam : Fin (m + 1) → ℤ} (hlam : Antitone lam) :
    CartanQuotient.degree (iwasawaExponent hπ (k₁ * torus π lam * k₂)) ≤
      CartanQuotient.degree lam := by
  rw [degree_eq, degree_eq, sum_iwasawaExponent hπ hk₁ hk₂]
  have := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    tailSum_le_tailSum_iwasawaExponent hπ hk₁ hk₂ hlam i
  linarith

end LocalField

end Langlands.GeneralLinear.IwasawaCartan
