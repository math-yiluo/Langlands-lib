import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylCovariantExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.RadicalExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointTransport

/-!
# The inducing characters along the forward and the common radicals

The scaling factor of the forward radical and the modulus of the common radical as products of
powers of the normalized block determinants `blockNorm B m i = ‖det m_i‖^{dim_ℝ F}`, and the identities between the inducing characters of `B` and `σB` that
they give. See the paired Markdown.
-/

noncomputable section

open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### Products over pairs of blocks -/

/-- A product over a set of ordered pairs of the ratios `d_a^{n_b} / d_b^{n_a}` collects into one
power of each `d_a`. -/
theorem prod_pair_ratio {r : ℕ} (n : Fin r → ℕ) (d : Fin r → ℝ) (hd : ∀ a, 0 < d a)
    (c : Fin r → Fin r → Prop) [DecidableRel c] :
    ∏ a, ∏ b, (if c a b then d a ^ n b / d b ^ n a else 1) =
      ∏ a, d a ^ ((∑ b, if c a b then (n b : ℝ) else 0) -
        ∑ b, if c b a then (n b : ℝ) else 0) := by
  have h1 : ∀ a b, (if c a b then d a ^ n b / d b ^ n a else 1) =
      d a ^ (if c a b then (n b : ℝ) else 0) * (d b ^ (if c a b then (n a : ℝ) else 0))⁻¹ := by
    intro a b
    split_ifs <;> simp [Real.rpow_natCast, div_eq_mul_inv]
  simp_rw [h1, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun a b => (d b ^ (if c a b then (n a : ℝ) else 0))⁻¹),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Real.rpow_sub (hd a), Real.rpow_sum_of_pos (hd a), Real.rpow_sum_of_pos (hd a),
    div_eq_mul_inv, Finset.prod_inv_distrib]

/-- A product over a set of upper pairs of blocks as a double product. -/
theorem prod_upperPair_subtype {r : ℕ} (P : Fin r → Fin r → Prop) [DecidableRel P]
    (g : Fin r → Fin r → ℝ) :
    ∏ x : {ij : {ij : Fin r × Fin r // ij.1 < ij.2} // P ij.1.1 ij.1.2}, g x.1.1.1 x.1.1.2 =
      ∏ a, ∏ b, if a < b ∧ P a b then g a b else 1 := by
  classical
  calc ∏ x : {ij : {ij : Fin r × Fin r // ij.1 < ij.2} // P ij.1.1 ij.1.2}, g x.1.1.1 x.1.1.2
      = ∏ x : {p : Fin r × Fin r // p.1 < p.2 ∧ P p.1 p.2}, g x.1.1 x.1.2 :=
        Fintype.prod_equiv (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun p : Fin r × Fin r => p.1 < p.2) (fun p => P p.1 p.2)) _ _ fun _ => rfl
    _ = ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ P p.1 p.2),
          g p.1 p.2 := (Finset.prod_subtype (p := fun p : Fin r × Fin r => p.1 < p.2 ∧ P p.1 p.2)
            _ (fun x => by simp) (fun p => g p.1 p.2)).symm
    _ = ∏ p : Fin r × Fin r, if p.1 < p.2 ∧ P p.1 p.2 then g p.1 p.2 else 1 :=
        Finset.prod_filter _ _
    _ = ∏ a, ∏ b, if a < b ∧ P a b then g a b else 1 := Fintype.prod_prod_type _

/-! ### Half exponents as sums -/

theorem blockHalfExponent_eq_sum {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    blockHalfExponent n i =
      ((∑ l, if i < l then (n l : ℝ) else 0) - ∑ l, if l < i then (n l : ℝ) else 0) / 2 := by
  simp only [blockHalfExponent, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite, Nat.cast_zero]

variable (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

theorem blockHalfExponent_permuted (i : Fin B.length) :
    blockHalfExponent (permutedShape B σ).size (σ i) =
      ((∑ l, if σ i < σ l then (B.size l : ℝ) else 0) -
        ∑ l, if σ l < σ i then (B.size l : ℝ) else 0) / 2 := by
  refine (blockHalfExponent_eq_sum (permutedShape B σ).size (σ i)).trans ?_
  congr 2
  · exact (Equiv.sum_comp σ (fun j => if σ i < j then
      ((permutedShape B σ).size j : ℝ) else 0)).symm.trans
      (Finset.sum_congr rfl fun l _ => by simp [permutedShape, BlockShape.permute])
  · exact (Equiv.sum_comp σ (fun j => if j < σ i then
      ((permutedShape B σ).size j : ℝ) else 0)).symm.trans
      (Finset.sum_congr rfl fun l _ => by simp [permutedShape, BlockShape.permute])

/-- The forward exponent: `Σ_{l < i, σ i < σ l} n_l - Σ_{l > i, σ l < σ i} n_l = ρ'_{σ i} - ρ_i`. -/
theorem forward_exponent (i : Fin B.length) :
    (∑ l, if σ i < σ l ∧ l < i then (B.size l : ℝ) else 0) -
        (∑ l, if σ l < σ i ∧ i < l then (B.size l : ℝ) else 0) =
      blockHalfExponent (permutedShape B σ).size (σ i) - blockHalfExponent B.size i := by
  have key : ∀ l, 2 * ((if σ i < σ l ∧ l < i then (B.size l : ℝ) else 0) -
      (if σ l < σ i ∧ i < l then (B.size l : ℝ) else 0)) =
      ((if σ i < σ l then (B.size l : ℝ) else 0) - (if σ l < σ i then (B.size l : ℝ) else 0)) -
        ((if i < l then (B.size l : ℝ) else 0) - (if l < i then (B.size l : ℝ) else 0)) := by
    intro l
    rcases lt_trichotomy i l with h | h | h
    · rcases lt_trichotomy (σ i) (σ l) with h' | h' | h'
      · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le]
      · exact absurd (σ.injective h') h.ne
      · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le]; ring
    · subst h; simp
    · rcases lt_trichotomy (σ i) (σ l) with h' | h' | h'
      · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le]; ring
      · exact absurd (σ.injective h') h.ne'
      · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => key l)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  rw [blockHalfExponent_permuted, blockHalfExponent_eq_sum]
  linarith

/-- The common exponent: `Σ_{l > i, σ l > σ i} n_l - Σ_{l < i, σ l < σ i} n_l = ρ_i + ρ'_{σ i}`. -/
theorem common_exponent (i : Fin B.length) :
    (∑ l, if σ i < σ l ∧ i < l then (B.size l : ℝ) else 0) -
        (∑ l, if σ l < σ i ∧ l < i then (B.size l : ℝ) else 0) =
      blockHalfExponent B.size i + blockHalfExponent (permutedShape B σ).size (σ i) := by
  have key : ∀ l, 2 * ((if σ i < σ l ∧ i < l then (B.size l : ℝ) else 0) -
      (if σ l < σ i ∧ l < i then (B.size l : ℝ) else 0)) =
      ((if i < l then (B.size l : ℝ) else 0) - (if l < i then (B.size l : ℝ) else 0)) +
        ((if σ i < σ l then (B.size l : ℝ) else 0) - (if σ l < σ i then (B.size l : ℝ) else 0)) := by
    intro l
    rcases lt_trichotomy i l with h | h | h
    · rcases lt_trichotomy (σ i) (σ l) with h' | h' | h'
      · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le]; ring
      · exact absurd (σ.injective h') h.ne
      · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le]
    · subst h; simp
    · rcases lt_trichotomy (σ i) (σ l) with h' | h' | h'
      · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le]
      · exact absurd (σ.injective h') h.ne'
      · simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le]; ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => key l)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [blockHalfExponent_permuted, blockHalfExponent_eq_sum]
  linarith

/-! ### The scaling factors as products of powers -/

/-- `‖det m_i‖^d`, `d = dim_ℝ F`: the normalized absolute value of the determinant of block `i`. -/
def blockNorm {n : ℕ} (A : BlockShape n) (m : A.Levi F) (i : Fin A.length) : ℝ :=
  ‖((m i : Langlands.GeneralLinear (A.size i) F) :
    Matrix (Fin (A.size i)) (Fin (A.size i)) F).det‖ ^ Module.finrank ℝ F

theorem blockNorm_pos {n : ℕ} (A : BlockShape n) (m : A.Levi F) (i : Fin A.length) :
    0 < blockNorm A m i :=
  pow_pos (norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero) _

theorem coe_orderedBlockScale {n : ℕ} (A : BlockShape n) (m : A.Levi F) (i j : Fin A.length) :
    (orderedBlockScale A m i j : ℝ) = blockNorm A m i ^ A.size j / blockNorm A m j ^ A.size i :=
  Real.coe_toNNReal _ (div_nonneg (pow_nonneg (blockNorm_pos A m i).le _)
    (pow_nonneg (blockNorm_pos A m j).le _))

/-- **The forward scaling** `forwardScale m = ∏_i (blockNorm B m i)^{ρ'_{σ i} - ρ_i}`, where
`blockNorm B m i = ‖det m_i‖^{dim_ℝ F}`. -/
theorem coe_forwardScale (m : B.Levi F) :
    (forwardScale B σ m : ℝ) = ∏ i, blockNorm B m i ^
      (blockHalfExponent (permutedShape B σ).size (σ i) - blockHalfExponent B.size i) := by
  have hσ : ∀ x, σ⁻¹ (σ x) = x := fun x => σ.symm_apply_apply x
  let n' : Fin B.length → ℕ := fun b => B.size (σ⁻¹ b)
  let d : Fin B.length → ℝ := fun a => blockNorm B m (σ⁻¹ a)
  have h1 : (forwardScale B σ m : ℝ) = ∏ a, ∏ b,
      if a < b ∧ σ⁻¹ b < σ⁻¹ a then d a ^ n' b / d b ^ n' a else 1 := by
    rw [forwardScale, NNReal.coe_prod]
    simp only [coe_orderedBlockScale]
    exact prod_upperPair_subtype (r := B.length) (fun a b => σ⁻¹ b < σ⁻¹ a)
      (fun a b => d a ^ n' b / d b ^ n' a)
  rw [h1, prod_pair_ratio n' d (fun a => blockNorm_pos _ _ _)
    (fun a b => a < b ∧ σ⁻¹ b < σ⁻¹ a), ← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [d, hσ]
  rw [← forward_exponent]
  congr 2
  · exact (Equiv.sum_comp σ _).symm.trans
      (Finset.sum_congr rfl fun l _ => by simp [n', hσ])
  · exact (Equiv.sum_comp σ _).symm.trans
      (Finset.sum_congr rfl fun l _ => by simp [n', hσ])

/-- **The modulus of the common radical**
`commonRadicalModulus m = ∏_i (blockNorm B m i)^{ρ_i + ρ'_{σ i}}`, where
`blockNorm B m i = ‖det m_i‖^{dim_ℝ F}`. -/
theorem coe_commonRadicalModulus (m : B.Levi F) :
    (commonRadicalModulus B σ m : ℝ) = ∏ i, blockNorm B m i ^
      (blockHalfExponent B.size i + blockHalfExponent (permutedShape B σ).size (σ i)) := by
  have hσ : ∀ x, σ⁻¹ (σ x) = x := fun x => σ.symm_apply_apply x
  let A := permutedShape B σ
  let n' : Fin B.length → ℕ := fun b => B.size (σ⁻¹ b)
  let d : Fin B.length → ℝ := fun a => blockNorm B m (σ⁻¹ a)
  have h1 : (commonRadicalModulus B σ m : ℝ) = ∏ a, ∏ b,
      if a < b ∧ σ⁻¹ a < σ⁻¹ b then d a ^ n' b / d b ^ n' a else 1 := by
    rw [show commonRadicalModulus B σ m = ∏ ij : {ij : A.UpperPair // σ⁻¹ ij.val.1 < σ⁻¹ ij.val.2},
      orderedBlockScale A (permutedLevi B σ m) ij.val.val.1 ij.val.val.2 from rfl, NNReal.coe_prod]
    simp only [coe_orderedBlockScale]
    exact prod_upperPair_subtype (r := B.length) (fun a b => σ⁻¹ a < σ⁻¹ b)
      (fun a b => d a ^ n' b / d b ^ n' a)
  rw [h1, prod_pair_ratio n' d (fun a => blockNorm_pos _ _ _)
    (fun a b => a < b ∧ σ⁻¹ a < σ⁻¹ b), ← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [d, hσ]
  rw [← common_exponent]
  congr 2
  · exact (Equiv.sum_comp σ _).symm.trans
      (Finset.sum_congr rfl fun l _ => by simp [n', hσ])
  · exact (Equiv.sum_comp σ _).symm.trans
      (Finset.sum_congr rfl fun l _ => by simp [n', hσ])

/-! ### The inducing characters -/

theorem inducingCharacter_eq_prod (s : Fin B.length → ℂ) (m : B.Levi F) :
    inducingCharacter B s m =
      ∏ i, ((blockNorm B m i : ℝ) : ℂ) ^ (s i + (blockHalfExponent B.size i : ℂ)) := by
  unfold inducingCharacter
  simp only [normalizedDeterminantAbs_apply]
  rfl

theorem inducingCharacter_permutedLevi (s₀ : Fin B.length → ℂ) (m : B.Levi F) :
    inducingCharacter (permutedShape B σ) (permutedParameter σ s₀) (permutedLevi B σ m) =
      ∏ i, ((blockNorm B m i : ℝ) : ℂ) ^
        (s₀ i + (blockHalfExponent (permutedShape B σ).size (σ i) : ℂ)) := by
  unfold inducingCharacter
  rw [← Equiv.prod_comp σ⁻¹ (fun i => ((blockNorm B m i : ℝ) : ℂ) ^
    (s₀ i + (blockHalfExponent (permutedShape B σ).size (σ i) : ℂ)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hσ : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
  simp only [normalizedDeterminantAbs_apply, permutedParameter, hσ]
  rfl

/-- **The character identity along the forward radical**:
`χ_{σs}(σ m) = forwardScale(m) χ_s(m)` for the inducing characters of `σB` and `B`. -/
theorem inducingCharacter_permutedLevi_eq (s : Fin B.length → ℂ) (m : B.Levi F) :
    inducingCharacter (permutedShape B σ) (permutedParameter σ s) (permutedLevi B σ m) =
      ((forwardScale B σ m : ℝ) : ℂ) * inducingCharacter B s m := by
  rw [inducingCharacter_permutedLevi, inducingCharacter_eq_prod, coe_forwardScale,
    Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos := blockNorm_pos B m i
  rw [Complex.ofReal_cpow hpos.le,
    ← Complex.cpow_add _ _ (by exact_mod_cast hpos.ne')]
  congr 1
  push_cast
  ring

/-- **The covariance character of the coefficient function**: for the parameters `s` of `B`
and `-σ s̄` of `σB`, `conj χ_{-σ s̄}(σ m) χ_s(m)` is the modulus of the common radical. -/
theorem conj_inducingCharacter_mul (s : Fin B.length → ℂ) (m : B.Levi F) :
    starRingEnd ℂ (inducingCharacter (permutedShape B σ)
        (permutedParameter σ fun i => -star (s i)) (permutedLevi B σ m)) *
      inducingCharacter B s m = ((commonRadicalModulus B σ m : ℝ) : ℂ) := by
  rw [inducingCharacter_permutedLevi, inducingCharacter_eq_prod, coe_commonRadicalModulus,
    map_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos := blockNorm_pos B m i
  have harg : (((blockNorm B m i : ℝ) : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hpos.le]
    exact Real.pi_ne_zero.symm
  have hconj : ∀ z : ℂ, starRingEnd ℂ (((blockNorm B m i : ℝ) : ℂ) ^ z) =
      ((blockNorm B m i : ℝ) : ℂ) ^ (starRingEnd ℂ z) := by
    intro z
    rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
  rw [hconj, Complex.ofReal_cpow hpos.le,
    ← Complex.cpow_add _ _ (by exact_mod_cast hpos.ne')]
  congr 1
  simp only [map_add, map_neg, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
  push_cast
  ring

/-! ### The shape `σ⁻¹(σB)` -/

theorem inducingCharacter_eq_of_shape_eq {C B : BlockShape N} (hC : C = B)
    (e : B.Levi F → C.Levi F) (he : ∀ m, HEq (e m) m) (s₁ : Fin C.length → ℂ)
    (s₂ : Fin B.length → ℂ) (hs : HEq s₁ s₂) (m : B.Levi F) :
    inducingCharacter C s₁ (e m) = inducingCharacter B s₂ m := by
  subst hC
  rw [eq_of_heq (he m), eq_of_heq hs]

theorem leviEmbedding_eq_of_shape_eq {C B : BlockShape N} (hC : C = B)
    (e : B.Levi F → C.Levi F) (he : ∀ m, HEq (e m) m) (m : B.Levi F) :
    C.leviEmbedding F (e m) = B.leviEmbedding F m := by
  subst hC
  rw [eq_of_heq (he m)]

/-- **The character identity along the reverse radical**: `forwardScale` of `σ⁻¹` for the shape
`σB` at `σ m`, times `χ_{σ s₀}(σ m)`, is `χ_{s₀}(m)`. -/
theorem forwardScale_reverse_mul (s₀ : Fin B.length → ℂ) (m : B.Levi F) :
    ((forwardScale (permutedShape B σ) σ⁻¹ (permutedLevi B σ m) : ℝ) : ℂ) *
        inducingCharacter (permutedShape B σ) (permutedParameter σ s₀) (permutedLevi B σ m) =
      inducingCharacter B s₀ m := by
  rw [← inducingCharacter_permutedLevi_eq (permutedShape B σ) σ⁻¹]
  exact inducingCharacter_eq_of_shape_eq (permutedShape_reverse B σ) (reverseLevi B σ)
    (reverseLevi_heq B σ) _ _ (permutedParameter_reverse_heq B σ s₀) m

/-- Conjugating by the reverse representative `w' = w_{σ⁻¹}` returns `σ m` to `m`:
`w' ι'(σ m) w'⁻¹ = ι(m)`. -/
theorem reverseWeyl_conj_permutedLevi (m : B.Levi F) :
    weylRepresentative F (permutedShape B σ) σ⁻¹ *
        (permutedShape B σ).leviEmbedding F (permutedLevi B σ m) *
        (weylRepresentative F (permutedShape B σ) σ⁻¹)⁻¹ = B.leviEmbedding F m := by
  rw [weylRepresentative_conj_permutedLevi]
  exact leviEmbedding_eq_of_shape_eq (permutedShape_reverse B σ) (reverseLevi B σ)
    (reverseLevi_heq B σ) m

end Langlands.NormalizedIntertwining.Archimedean
