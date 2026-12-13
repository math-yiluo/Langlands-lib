import Langlands.Group.GL.CartanBlockProjection
import Langlands.Group.GL.TorusConjugateIntegralGeneration
import Langlands.Group.GL.CartanCellCountProof

/-! # Relative index for Cartan stabilizers with the same exponent walls -/

noncomputable section

namespace Langlands.GeneralLinear.TorusConjugateIntegral

open Matrix Langlands.Conductor Iwasawa IntegralReduction IsLocalRing CartanQuotient
  CartanQuotient.CellCount

variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation F Γ₀} {m : ℕ} {ϖ : Fˣ}

local notation "L" => Fin (m + 1) → ℤ
local notation "K" => integralSubgroup v.integer m

lemma val_conj (v : Valuation F Γ₀) (ϖ : Fˣ) (f : L) (g : GeneralLinear (m + 1) F)
    (i j : Fin (m + 1)) :
    v (((torus ϖ f)⁻¹ * g * torus ϖ f) i j) = v (g i j) / v (ϖ : F) ^ (f i - f j) := by
  rw [torus_conj_apply, map_mul, map_mul, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_inv₀, map_zpow₀, map_zpow₀,
    zpow_sub₀ (valuation_pos v ϖ).ne', div_div_eq_mul_div, div_eq_mul_inv]
  ac_rfl

theorem mem_conjIntegral_iff_le (ϖ : Fˣ) (f : L) {g : GeneralLinear (m + 1) F} (hg : g ∈ K) :
    g ∈ conjIntegral v ϖ f ↔ ∀ i j, v (g i j) ≤ v (ϖ : F) ^ (f i - f j) := by
  have h (i j) : ((torus ϖ f)⁻¹ * g * torus ϖ f) i j ∈ v.integer ↔
      v (g i j) ≤ v (ϖ : F) ^ (f i - f j) := by
    rw [Valuation.mem_integer_iff, val_conj, div_le_iff₀ (zpow_pos (valuation_pos v ϖ) _), one_mul]
  exact ⟨fun hmem i j => (h i j).mp (((mem_integralSubgroup _ _ _).mp
    ((mem_conjIntegral v _).mp hmem).2).1 i j), fun he =>
    mem_conjIntegral_of_entries hg fun i j => (h _ _).mpr (he i j)⟩

lemma conjIntegral_le_of_gaps (hϖ : IsUniformizingElement v ϖ) {f g : L} (hf : Antitone f)
    (hle : ∀ i j, i ≤ j → f i - f j ≤ g i - g j) :
    conjIntegral v ϖ g ≤ conjIntegral v ϖ f := by
  intro a ha
  have hk := ((mem_conjIntegral v _).mp ha).1
  rw [mem_conjIntegral_iff_le _ _ hk] at ha ⊢
  intro i j
  rcases le_total i j with hij | hij
  · exact (ha i j).trans ((zpow_right_strictAnti₀ (valuation_pos v ϖ) hϖ.1).antitone
      (hle i j hij))
  · have h := (Valuation.mem_integer_iff v _).mp (((mem_integralSubgroup _ _ _).mp hk).1 i j)
    exact h.trans (by simpa using (zpow_right_strictAnti₀ (valuation_pos v ϖ) hϖ.1).antitone (sub_nonpos.mpr (hf hij)))

/-- Conjugate the Cartan stabilizer to integral matrices and reduce modulo the maximal ideal. -/
def conjReduction (v : Valuation F Γ₀) (ϖ : Fˣ) (f : L) :
    conjIntegral v ϖ f →* GeneralLinear (m + 1) (ResidueField v.integer) :=
  (reduction v.integer m).comp (conjIntegralConj ϖ f)

lemma conjReduction_zero {f : L} (a : conjIntegral v ϖ f) (i j : Fin (m + 1)) :
    conjReduction v ϖ f a i j = 0 ↔ v (a.val i j) < v (ϖ : F) ^ (f i - f j) := by
  rw [conjReduction, MonoidHom.comp_apply, reduction_apply, residue_eq_zero_iff]
  have he (x : v.integer) : x ∈ maximalIdeal v.integer ↔ v (x : F) < 1 := v.mem_maximalIdeal_iff
  rw [he, integralEquiv_symm_apply_val, conjIntegralConj_val, val_conj,
    div_lt_iff₀ (zpow_pos (valuation_pos v ϖ) _), one_mul]

lemma conjReduction_upper (hϖ : IsUniformizingElement v ϖ) {f : L} {r : ℕ}
    (hd : ∀ i j : Fin (m + 1), i.val < r → r ≤ j.val → f j < f i)
    (a : conjIntegral v ϖ f) (i j : Fin (m + 1)) (hi : r ≤ i.val) (hj : j.val < r) :
    conjReduction v ϖ f a i j = 0 := by
  rw [conjReduction_zero]
  have hk := ((mem_conjIntegral v _).mp a.property).1
  have h := (Valuation.mem_integer_iff v _).mp (((mem_integralSubgroup _ _ _).mp hk).1 i j)
  exact h.trans_lt (by simpa using (zpow_right_strictAnti₀ (valuation_pos v ϖ) hϖ.1) (sub_neg.mpr (hd j i hj hi)))

lemma lt_pow_iff (hϖ : IsUniformizingElement v ϖ) (x : F) (t : ℤ) :
    v x < v (ϖ : F) ^ t ↔ v x ≤ v (ϖ : F) ^ (t + 1) := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact iff_of_true (zpow_pos (valuation_pos v ϖ) _) zero_le
  obtain ⟨u, hu⟩ := hϖ.2 x hx
  have h := zpow_right_strictAnti₀ (valuation_pos v ϖ) hϖ.1
  rw [hu, h.lt_iff_gt, h.le_iff_ge]
  omega

lemma mem_step_iff (hϖ : IsUniformizingElement v ϖ) {f : L} (r : ℕ)
    (a : conjIntegral v ϖ f) :
    a.val ∈ conjIntegral v ϖ (f + coweight (m+1) r) ↔
      ∀ i j : Fin (m+1), i.val < r → r ≤ j.val → conjReduction v ϖ f a i j = 0 := by
  have hk := ((mem_conjIntegral v _).mp a.property).1
  have ha := (mem_conjIntegral_iff_le ϖ f hk).mp a.property
  rw [mem_conjIntegral_iff_le _ _ hk]
  simp only [Pi.add_apply, coweight, conjReduction_zero, lt_pow_iff hϖ]
  constructor
  · intro h i j hi hj
    simpa [hi, not_lt.mpr hj, add_sub_right_comm] using h i j
  · intro h i j
    by_cases hij : i.val < r ∧ r ≤ j.val
    · simpa [hij.1, not_lt.mpr hij.2, add_sub_right_comm] using h i j hij.1 hij.2
    · apply (ha i j).trans
      apply (zpow_right_strictAnti₀ (valuation_pos v ϖ) hϖ.1).antitone
      split_ifs <;> omega

lemma exists_conjReduction_shear (hϖ : IsUniformizingElement v ϖ) {f : L} (hf : Antitone f)
    (r : ℕ) (x : CartanBlock.Block (m+1) r → ResidueField v.integer) :
    ∃ a : conjIntegral v ϖ f, conjReduction v ϖ f a = CartanBlock.shear r x := by
  let b := IntegralReduction.lift v.integer m (CartanBlock.shear r x)
  have hb : b.val ∈ conjIntegral v ϖ (-f) := by
    rw [mem_conjIntegral_iff_le _ _ b.property]
    intro i j
    rcases le_or_gt i j with hij | hij
    · have h := (Valuation.mem_integer_iff v _).mp (((mem_integralSubgroup _ _ _).mp b.property).1 i j)
      apply h.trans
      have he : (-f) i - (-f) j ≤ 0 := sub_nonpos.mpr (neg_le_neg (hf hij))
      simpa using (zpow_right_strictAnti₀ (valuation_pos v ϖ) hϖ.1).antitone he
    · have he : CartanBlock.shear r x i j = 0 := by
        change (1 + CartanBlock.rectangle r x) i j = 0
        have hn : ¬ (i.val < r ∧ r ≤ j.val) := by omega
        simp [hij.ne', CartanBlock.rectangle, hn]
      simp only [b, lift_apply, he, residueSection_zero, ZeroMemClass.coe_zero, map_zero]
      exact zero_le
  have ht : torus ϖ (-f) = (torus ϖ f)⁻¹ := by
    rw [torus_inv]
    simp [torus, zpow_neg]
  have ha := ((mem_conjIntegral v _).mp hb).2
  rw [ht, inv_inv] at ha
  have he : (torus ϖ f)⁻¹ * (torus ϖ f * b.val * (torus ϖ f)⁻¹) * torus ϖ f = b.val := by
    simp [mul_assoc]
  let a : conjIntegral v ϖ f := ⟨_, (mem_conjIntegral v _).mpr ⟨ha, he.symm ▸ b.property⟩⟩
  have hab : conjIntegralConj ϖ f a = b := Subtype.ext he
  rw [← reduction_lift v.integer m (CartanBlock.shear r x)]
  exact ⟨a, congrArg (reduction v.integer m) hab⟩

theorem relIndex_step (hϖ : IsUniformizingElement v ϖ) {f : L} (hf : Antitone f) {r : ℕ}
    (hd : ∀ i j : Fin (m + 1), i.val < r → r ≤ j.val → f j < f i)
    [Finite (ResidueField v.integer)] :
    (conjIntegral v ϖ (f + coweight (m+1) r)).relIndex (conjIntegral v ϖ f) =
      Nat.card (ResidueField v.integer) ^ Nat.card (Block (m+1) r) :=
  CartanBlock.index_eq r (conjReduction v ϖ f) ((conjIntegral v ϖ (f + coweight (m+1) r)).subgroupOf
    (conjIntegral v ϖ f)) (conjReduction_upper hϖ hd) (mem_step_iff hϖ r)
      (exists_conjReduction_shear hϖ hf r)

lemma conjIntegral_add_le (hϖ : IsUniformizingElement v ϖ) {f g : L} (hf : Antitone f)
    (hg : Antitone g) : conjIntegral v ϖ (f + g) ≤ conjIntegral v ϖ f := by
  apply conjIntegral_le_of_gaps hϖ hf
  intro i j hij
  simp only [Pi.add_apply, add_sub_add_comm]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (hg hij))

variable [Finite (ResidueField v.integer)]

/-- Increasing gaps without splitting equal exponents costs one residue-field factor
per unit of increase in the sum of the positive-root differences. -/
theorem relIndex_add (hϖ : IsUniformizingElement v ϖ) {f g : L} (hf : Antitone f)
    (hg : Antitone g) (hs : ∀ i j, g j < g i → f j < f i) :
    (conjIntegral v ϖ (f + g)).relIndex (conjIntegral v ϖ f) =
      Nat.card (ResidueField v.integer) ^ (degree g).toNat := by
  by_cases hc : ∀ i j, g i = g j
  · have he : conjIntegral v ϖ (f + g) = conjIntegral v ϖ f := by
      refine le_antisymm (conjIntegral_add_le hϖ hf hg) ?_
      apply conjIntegral_le_of_gaps hϖ (hf.add hg)
      intro i j _
      simp only [hc i j, add_sub_add_right_eq_sub, le_refl]
    have hd : degree g = 0 := Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => by rw [hc i j, sub_self]
    rw [he, Subgroup.relIndex_self, hd, Int.toNat_zero, pow_zero]
  obtain ⟨r, hr, hrm, hd⟩ := exists_descent hg hc
  have hcut (i j : Fin (m+1)) (hi : i.val < r) (hj : r ≤ j.val) : f j < f i := by
    apply hs
    exact lt_of_le_of_lt (hg (show (⟨r, hrm⟩ : Fin (m+1)) ≤ j from hj))
      (hd.trans_le (hg (show i ≤ (⟨r-1, by omega⟩ : Fin (m+1)) from Fin.mk_le_mk.mpr (by omega))))
  let u := g - coweight (m+1) r
  have hu : Antitone u := antitone_sub_coweight hg hr hrm hd
  have hcow : Antitone (coweight (m+1) r) := by
    intro i j hij
    unfold coweight
    split_ifs <;> omega
  have hsu (i j) (h : u j < u i) : f j < f i := by
    have hij := lt_of_not_ge (fun hji => h.not_ge (hu hji))
    apply hs
    have := hcow hij.le
    simp only [u, Pi.sub_apply] at h
    omega
  have he : u + coweight (m+1) r = g := sub_add_cancel _ _
  have hdg : degree g = degree u + Nat.card (Block (m+1) r) := by
    rw [← he, degree_add, degree_coweight]
  have hpos : 0 < Nat.card (Block (m+1) r) := by
    have : Nonempty (Block (m+1) r) :=
      ⟨⟨(⟨r-1, by omega⟩, ⟨r, hrm⟩), by simp only; omega⟩⟩
    exact Nat.card_pos
  have hnn := degree_nonneg u hu
  have ih := relIndex_add hϖ hf hu hsu
  have hfu : Antitone (f + u) := hf.add hu
  have hx := relIndex_step hϖ hfu (r := r) fun i j hi hj =>
    add_lt_add_of_lt_of_le (hcut i j hi hj) (hu (show i ≤ j by omega))
  rw [← he, ← add_assoc, ← Subgroup.relIndex_mul_relIndex _ _ _
    (conjIntegral_add_le hϖ hfu hcow) (conjIntegral_add_le hϖ hf hu), hx, ih,
    ← pow_add, he, show Nat.card (Block (m+1) r) + (degree u).toNat = (degree g).toNat by omega]
termination_by (degree g).toNat
decreasing_by
  change (degree u).toNat < (degree g).toNat
  omega

/-- Stabilizer index under a positive integral dilation of the Cartan parameter. -/
theorem relIndex_succ_smul (hϖ : IsUniformizingElement v ϖ) {f : L} (hf : Antitone f) (n : ℕ) :
    (conjIntegral v ϖ ((n+1) • f)).relIndex (conjIntegral v ϖ f) =
      Nat.card (ResidueField v.integer) ^ (n * (degree f).toNat) := by
  have hn : Antitone (n • f) := fun _ _ h => nsmul_le_nsmul_right (hf h) n
  have hs : ∀ i j, (n • f) j < (n • f) i → f j < f i := fun i j h =>
    lt_of_not_ge fun h' => h.not_ge (nsmul_le_nsmul_right h' n)
  have hd : degree (n • f) = n • degree f := by
    simp only [degree, Pi.smul_apply, Finset.smul_sum, smul_sub]
  rw [succ_nsmul, add_comm (n • f) f, relIndex_add hϖ hf hn hs, hd, nsmul_eq_mul, 
    Int.toNat_mul (Int.natCast_nonneg _) (degree_nonneg f hf),
    Int.toNat_natCast]

end Langlands.GeneralLinear.TorusConjugateIntegral
