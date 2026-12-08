import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationReductionProof
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueStatement
import Langlands.Representation.Archimedean.RealUnitaryHermitianParameterStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryPairFactorConjugationComplex

/-!
# Conjugation of the real Rankin–Selberg factors of unitarizable pairs

The real half `UnitaryPairFactorConjugationFor ℝ realParameterSystem` of
`UnitaryPairFactorConjugationStatement`, derived from the uniqueness of the Langlands data of
`GL_n(ℝ)` (`RealLanglandsQuotientUniqueStatement`) and the Hermitian symmetry of the Langlands
parameter of a unitarizable module (`RealUnitaryLanglandsParameterHermitianStatement`). See the
paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Matrix TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealUnitary

open Langlands.LocalFactor.Archimedean Langlands.Global.RankinSelbergGlobal.RealLocalJacquet
open Langlands.Archimedean.ComplexUnitary

/-! ### Blocks with the same factors -/

/-- The data on which the `L`- and `ε`-factors of a real block depend: the parity and the
exponent of a character, the absolute value of the weight and the exponent of an induced
block. -/
def realBlockKey : RealBlock → (Fin 2 × ℂ) ⊕ (ℕ × ℂ)
  | .character d => .inl (d.parity, d.exponent)
  | .induced d => .inr (d.weight.natAbs, d.exponent)

/-- Products of a function that factors through `key` agree on lists whose images under `key`
are permutations of each other. -/
theorem prod_map_eq_of_perm_map {α β M : Type*} [CommMonoid M] (key : α → β) (f : α → M)
    (hf : ∀ x y, key x = key y → f x = f y) {xs ys : List α}
    (h : (xs.map key).Perm (ys.map key)) : (xs.map f).prod = (ys.map f).prod := by
  classical
  let g : β → M := fun k => if hk : ∃ x, key x = k then f hk.choose else 1
  have hg : ∀ x, f x = g (key x) := by
    intro x
    have hk : ∃ y, key y = key x := ⟨x, rfl⟩
    show f x = dite _ _ _
    rw [dite_eq_left hk]
    exact hf _ _ (Exists.choose_spec hk).symm
  have e : ∀ l : List α, l.map f = (l.map key).map g := by
    intro l
    rw [List.map_map]
    exact List.map_congr_left fun x _ => hg x
  rw [e xs, e ys]
  exact (h.map g).prod_eq

theorem lFactor_eq_of_key_eq {x y : RealBlock} (h : realBlockKey x = realBlockKey y) :
    x.lFactor = y.lFactor := by
  rw [← x.gammaBlock_factor, ← y.gammaBlock_factor]
  cases x <;> cases y <;>
    simp_all [realBlockKey, RealBlock.gammaBlock]

/-- The sign of a nonzero real number, raised to an integer power, depends only on the
absolute value of the exponent. -/
theorem sign_zpow_eq_pow_natAbs (a : ℝˣ) (l : ℤ) :
    ((((a : ℝ) / |(a : ℝ)| : ℝ) : ℂ)) ^ l = ((((a : ℝ) / |(a : ℝ)| : ℝ) : ℂ)) ^ l.natAbs := by
  rcases lt_or_gt_of_ne a.ne_zero with h | h
  · have h1 : (a : ℝ) / |(a : ℝ)| = -1 := by
      rw [abs_of_neg h, div_neg, div_self h.ne]
    rw [h1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_pow_natAbs_eq_zpow]
  · have h1 : (a : ℝ) / |(a : ℝ)| = 1 := by
      rw [abs_of_pos h, div_self h.ne']
    rw [h1, Complex.ofReal_one, one_zpow, one_pow]

theorem coe_character_realToComplex (d : ComplexCharacterData) (a : ℝˣ) :
    (d.character (realToComplex a) : ℂ) =
      ((((a : ℝ) / |(a : ℝ)| : ℝ) : ℂ)) ^ d.weight.natAbs *
        ((|(a : ℝ)| : ℝ) : ℂ) ^ (2 * d.exponent) := by
  rw [d.character_eq]
  have h1 : (((realToComplex a : ℂˣ) : ℂ)) = ((a : ℝ) : ℂ) := rfl
  have h2 : ‖((a : ℝ) : ℂ)‖ = |(a : ℝ)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h2, ← sign_zpow_eq_pow_natAbs]
  push_cast
  rfl

theorem coe_epsilon_eq_of_key_eq {x y : RealBlock} (h : realBlockKey x = realBlockKey y)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : ℂ) :
    (x.epsilon a c hc s : ℂ) = (y.epsilon a c hc s : ℂ) := by
  rw [RealBlock.coe_epsilon, RealBlock.coe_epsilon]
  cases x <;> cases y <;>
    simp only [realBlockKey, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq] at h
  · obtain ⟨hp, he⟩ := h
    simp only [RealBlock.rank, RealBlock.coe_determinant_character,
      RealBlock.coe_standardEpsilon_character, RealCharacterData.character_eq, hp, he]
  · obtain ⟨hw, he⟩ := h
    simp only [RealBlock.rank, RealBlock.coe_determinant_induced,
      RealBlock.coe_standardEpsilon_induced, coe_character_realToComplex, hw, he]

theorem coe_realEpsilon_eq_prod (xs : List RealBlock) (a : ℝˣ) (c : NNReal) (hc : 0 < c)
    (s : ℂ) : (realEpsilon xs a c hc s : ℂ) = (xs.map fun x => (x.epsilon a c hc s : ℂ)).prod := by
  rw [realEpsilon, ← Units.coeHom_apply, map_list_prod, List.map_map]
  rfl

/-! ### Conjugation of the factors of a block -/

/-- The sign `det x(-1)` of a real block: `(-1)^ε` for `sgn^ε |·|^t` and `(-1)^{|m|+1}` for
the block induced from `(z/|z|)^m |z|^{2t}`. -/
def realBlockSign : RealBlock → ℂ
  | .character d => (-1 : ℂ) ^ d.parity.val
  | .induced d => (-1 : ℂ) ^ (d.weight.natAbs + 1)

theorem conj_lFactor_denominator_conjExponent (y : RealBlock) (z : ℂ) :
    conj ((realBlockConjExponent y).lFactor.denominator (conj z)) = y.lFactor.denominator z := by
  cases y with
  | character d =>
    change conj (Complex.Gammaℝ (conj z + (conj d.exponent + (d.parity.val : ℂ))))⁻¹ =
      (Complex.Gammaℝ (z + (d.exponent + (d.parity.val : ℂ))))⁻¹
    rw [map_inv₀, show conj z + (conj d.exponent + (d.parity.val : ℂ)) =
      conj (z + (d.exponent + (d.parity.val : ℂ))) by
        rw [map_add, map_add, map_natCast], Complex.Gammaℝ_conj, Complex.conj_conj]
  | induced d =>
    change conj (Complex.Gammaℂ (conj z + (conj d.exponent + (d.weight.natAbs : ℂ) / 2)))⁻¹ =
      (Complex.Gammaℂ (z + (d.exponent + (d.weight.natAbs : ℂ) / 2)))⁻¹
    rw [map_inv₀, show conj z + (conj d.exponent + (d.weight.natAbs : ℂ) / 2) =
      conj (z + (d.exponent + (d.weight.natAbs : ℂ) / 2)) by
        rw [map_add, map_add, map_div₀, map_natCast, map_ofNat], Complex.Gammaℂ_conj,
      Complex.conj_conj]

theorem conj_abs_cpow (a : ℝˣ) (w : ℂ) :
    conj (((|(a : ℝ)| : ℝ) : ℂ) ^ w) = ((|(a : ℝ)| : ℝ) : ℂ) ^ conj w := by
  have harg : ((|(a : ℝ)| : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (abs_nonneg _)]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

theorem conj_epsilon_conjExponent (y : RealBlock) (a : ℝˣ) (c : NNReal) (hc : 0 < c) (z : ℂ) :
    conj ((realBlockConjExponent y).epsilon a c hc (conj z) : ℂ) =
      realBlockSign y * (y.epsilon a c hc z : ℂ) := by
  rw [RealBlock.coe_epsilon, RealBlock.coe_epsilon]
  cases y with
  | character d =>
    have hdet : ((realBlockConjExponent (RealBlock.character d)).determinant a : ℂ) =
        ((((a : ℝ) / |(a : ℝ)| : ℝ) : ℂ)) ^ d.parity.val *
          ((|(a : ℝ)| : ℝ) : ℂ) ^ conj d.exponent :=
      RealCharacterData.character_eq _ a
    change conj (((c : ℂ) ^ 1 * _ * ((|(a : ℝ)| : ℝ) : ℂ) ^ (((1 : ℕ) : ℂ) * (conj z - 1)) *
      Complex.I ^ d.parity.val)) = _
    rw [hdet, RealBlock.coe_determinant_character, RealCharacterData.character_eq]
    simp only [RealBlock.rank, realBlockSign, RealBlock.coe_standardEpsilon_character, map_mul,
      map_pow, conj_abs_cpow, Complex.conj_ofReal, Complex.conj_conj, map_sub, map_one,
      map_natCast, Complex.conj_I]
    rw [neg_pow]
    ring
  | induced d =>
    have hdet : ((realBlockConjExponent (RealBlock.induced d)).determinant a : ℂ) =
        (((a : ℝ) / |(a : ℝ)| : ℝ) : ℂ) * (((((a : ℝ) / |(a : ℝ)| : ℝ) : ℂ)) ^
          d.weight.natAbs * ((|(a : ℝ)| : ℝ) : ℂ) ^ (2 * conj d.exponent)) := by
      rw [show realBlockConjExponent (RealBlock.induced d) =
          RealBlock.induced (characterOfParams d.weight (conj d.exponent)) from rfl,
        RealBlock.coe_determinant_induced, coe_character_realToComplex]
      rfl
    change conj (((c : ℂ) ^ 2 * _ * ((|(a : ℝ)| : ℝ) : ℂ) ^ (((2 : ℕ) : ℂ) * (conj z - 1)) *
      Complex.I ^ (d.weight.natAbs + 1))) = _
    rw [hdet, RealBlock.coe_determinant_induced, coe_character_realToComplex]
    simp only [RealBlock.rank, realBlockSign, RealBlock.coe_standardEpsilon_induced, map_mul,
      map_pow, conj_abs_cpow, Complex.conj_ofReal, Complex.conj_conj, map_sub, map_one,
      map_natCast, map_ofNat, Complex.conj_I]
    rw [neg_pow]
    ring

/-! ### The blocks of the pair -/

theorem key_tensor_hermitian (x x' : RealBlock) :
    ((realHermitianBlock x').tensor (dualBlock (realHermitianBlock x))).map realBlockKey =
      (x.tensor (dualBlock x')).map (realBlockKey ∘ realBlockConjExponent) := by
  cases x <;> cases x' <;>
    simp only [realHermitianBlock, realHermitianDualBlock, realBlockConjExponent, dualBlock,
      RealBlock.tensor, List.map_cons, List.map_nil, Function.comp_apply, realBlockKey,
      List.cons.injEq, and_true, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      RealCharacterData.inverse, ComplexCharacterData.inverse, RealCharacterData.mul,
      ComplexCharacterData.mul, ComplexCharacterData.twistReal, ComplexCharacterData.conj,
      hermitianData, conjugateData, complexCharacterDataInv, RealJacquetFrobenius.charData,
      characterOfParams]
  all_goals
    first
    | exact ⟨add_comm _ _, by simp only [map_add, map_neg]; ring⟩
    | exact ⟨by rw [Int.natAbs_eq_natAbs_iff]; omega, by simp only [map_add, map_neg]; ring⟩
    | exact ⟨⟨by rw [Int.natAbs_eq_natAbs_iff]; omega, by simp only [map_add, map_neg]; ring⟩,
        by rw [Int.natAbs_eq_natAbs_iff]; omega, by simp only [map_add, map_neg]; ring⟩

theorem flatMap_flatMap_perm_swap {α β γ : Type*} (l₁ : List α) (l₂ : List β)
    (f : α → β → List γ) :
    (l₁.flatMap fun a => l₂.flatMap (f a)).Perm (l₂.flatMap fun b => l₁.flatMap fun a => f a b) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_bind, ← Multiset.coe_bind]
  simp only [← Multiset.coe_bind]
  exact Multiset.bind_bind _ _

/-- The keys of the blocks of `h(xs') × h(xs)^∨` are, up to order, those of the exponent
conjugates of the blocks of `xs × (xs')^∨`. -/
theorem key_realPairBlocks_hermitian (xs xs' : List RealBlock) :
    ((realPairBlocks (xs'.map realHermitianBlock)
        ((xs.map realHermitianBlock).map dualBlock)).map realBlockKey).Perm
      (((realPairBlocks xs (xs'.map dualBlock)).map realBlockConjExponent).map realBlockKey) := by
  have e1 : (realPairBlocks (xs'.map realHermitianBlock)
      ((xs.map realHermitianBlock).map dualBlock)).map realBlockKey =
      xs'.flatMap fun x' => xs.flatMap fun x =>
        (x.tensor (dualBlock x')).map (realBlockKey ∘ realBlockConjExponent) := by
    have e0 : (realPairBlocks (xs'.map realHermitianBlock)
        ((xs.map realHermitianBlock).map dualBlock)).map realBlockKey =
        xs'.flatMap fun x' => xs.flatMap fun x =>
          ((realHermitianBlock x').tensor (dualBlock (realHermitianBlock x))).map realBlockKey := by
      simp only [realPairBlocks, List.flatMap_map, List.map_flatMap, List.map_map,
        Function.comp_def]
    simp_rw [key_tensor_hermitian] at e0
    exact e0
  have e2 : ((realPairBlocks xs (xs'.map dualBlock)).map realBlockConjExponent).map
      realBlockKey = xs.flatMap fun x => xs'.flatMap fun x' =>
        (x.tensor (dualBlock x')).map (realBlockKey ∘ realBlockConjExponent) := by
    simp only [realPairBlocks, List.flatMap_map, List.map_flatMap, List.map_map]
  rw [e1, e2]
  exact flatMap_flatMap_perm_swap xs' xs fun x' x =>
    (x.tensor (dualBlock x')).map (realBlockKey ∘ realBlockConjExponent)

theorem neg_one_pow_sq (k : ℕ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem neg_one_zpow_sq (l : ℤ) : ((-1 : ℂ) ^ l) ^ 2 = 1 := by
  rw [← neg_one_pow_natAbs_eq_zpow, neg_one_pow_sq]

/-- The signs of the blocks of `x ⊗ (x')^∨` multiply to `det x(-1)^{rank x'} det x'(-1)^{rank x}`. -/
theorem prod_sign_tensor (x x' : RealBlock) :
    ((x.tensor (dualBlock x')).map realBlockSign).prod =
      realBlockSign x ^ x'.rank * realBlockSign x' ^ x.rank := by
  cases x <;> cases x' <;>
    simp only [dualBlock, RealBlock.tensor, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, realBlockSign, RealBlock.rank, RealCharacterData.mul,
      RealCharacterData.inverse, ComplexCharacterData.twistReal, ComplexCharacterData.inverse,
      ComplexCharacterData.mul, ComplexCharacterData.conj]
  · rw [Fin.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add, pow_one, pow_one]
  · rw [Int.natAbs_neg, neg_one_pow_sq, one_mul, pow_one]
  · rw [neg_one_pow_sq, mul_one, pow_one]
  · rename_i d d'
    rw [neg_one_pow_sq, neg_one_pow_sq, one_mul, pow_succ, pow_succ, neg_one_pow_natAbs_eq_zpow,
      neg_one_pow_natAbs_eq_zpow, neg_neg, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
      zpow_neg, neg_one_zpow_inv_self]
    linear_combination ((-1 : ℂ) ^ d'.weight) ^ 2 * neg_one_zpow_sq d.weight +
      neg_one_zpow_sq d'.weight

theorem prod_sign_flatMap_tensor (x : RealBlock) (xs' : List RealBlock) :
    (((xs'.map dualBlock).flatMap x.tensor).map realBlockSign).prod =
      realBlockSign x ^ realRank xs' * (xs'.map realBlockSign).prod ^ x.rank := by
  induction xs' with
  | nil => simp [realRank]
  | cons x' xs' ih =>
    rw [List.map_cons, List.flatMap_cons, List.map_append, List.prod_append, ih,
      prod_sign_tensor, realRank_cons, List.map_cons, List.prod_cons, pow_add, mul_pow]
    ring

theorem prod_sign_realPairBlocks (xs xs' : List RealBlock) :
    ((realPairBlocks xs (xs'.map dualBlock)).map realBlockSign).prod =
      (xs.map realBlockSign).prod ^ realRank xs' *
        (xs'.map realBlockSign).prod ^ realRank xs := by
  induction xs with
  | nil => simp [realPairBlocks, realRank]
  | cons x xs ih =>
    rw [realPairBlocks, List.flatMap_cons, ← realPairBlocks, List.map_append, List.prod_append,
      ih, prod_sign_flatMap_tensor, List.map_cons, List.prod_cons, realRank_cons, pow_add,
      mul_pow]
    ring

/-! ### The central character -/

/-- The product of the characters of the diagonal positions at `-1` is the product of the
signs of the blocks. -/
theorem prod_range_realPositionCharacter_neg_one (ds : List RealBlock) :
    ∏ i ∈ Finset.range (realRank ds), realPositionCharacter ds i (-1) =
      (ds.map realBlockSign).prod := by
  have habs : |((-1 : ℝˣ) : ℝ)| = 1 := by simp
  have hsgn : (((((-1 : ℝˣ) : ℝ) / |((-1 : ℝˣ) : ℝ)| : ℝ)) : ℂ) = -1 := by simp
  induction ds with
  | nil => simp [realRank]
  | cons x ds ih =>
    cases x with
    | character d =>
      rw [realRank_cons, show (RealBlock.character d).rank = 1 from rfl, add_comm,
        Finset.prod_range_succ', List.map_cons, List.prod_cons]
      change (∏ i ∈ Finset.range (realRank ds), realPositionCharacter ds i (-1)) *
        (d.character (-1) : ℂ) = _
      rw [ih, d.character_eq, hsgn, habs]
      simp only [realBlockSign, Complex.ofReal_one, Complex.one_cpow, mul_one]
      ring
    | induced d =>
      rw [realRank_cons, show (RealBlock.induced d).rank = 2 from rfl, add_comm,
        Finset.prod_range_succ', Finset.prod_range_succ', List.map_cons, List.prod_cons]
      change (∏ i ∈ Finset.range (realRank ds), realPositionCharacter ds i (-1)) *
        realInducedSecondCharacter d (-1) * realInducedFirstCharacter d (-1) = _
      rw [ih]
      unfold realInducedFirstCharacter realInducedSecondCharacter
      rw [hsgn, habs]
      simp only [realBlockSign, Complex.ofReal_one, Complex.one_cpow, mul_one]
      ring

/-- The central element `-1` of `O(n)` acts on the `O(n)`-finite functions of a real standard
module by the product of the position characters at `-1`. -/
theorem realStandardRep_neg_one (n : ℕ) (ds : List RealBlock)
    (f : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)) :
    realStandardRep n ds (-1) f = (∏ i : Fin n, realPositionCharacter ds i (-1)) • f := by
  apply Subtype.ext
  funext g
  rw [realStandardRep_apply_coe]
  change (f : Langlands.GeneralLinear n ℝ → ℂ) (g * Unitary.toUnits (-1)) =
    (∏ i : Fin n, realPositionCharacter ds i (-1)) * (f : Langlands.GeneralLinear n ℝ → ℂ) g
  have key := f.2.1.1.2 (fun _ => -1) 1 g
  convert key using 2
  · apply Units.ext
    have h1 : ((-1 : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = -1 := rfl
    have h2 : (Matrix.diagonal fun _ : Fin n => (-1 : ℝ)) = -1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    simp [h1, h2]
  · simp [principalSeriesCharacter]

/-- The `L`-factor half of the conjugation of the pair factors, for parameters stable under
`realHermitianBlock` up to order. -/
theorem conj_realPairLFactor_hermitian {xs ys xs' ys' : List RealBlock}
    (hy : ys.Perm (xs.map realHermitianBlock)) (hy' : ys'.Perm (xs'.map realHermitianBlock))
    (z : ℂ) :
    conj ((realPairLFactor ys' (ys.map dualBlock)).denominator (conj z)) =
      (realPairLFactor xs (xs'.map dualBlock)).denominator z := by
  have H := ((realPairBlocks_perm hy' (hy.map dualBlock)).map realBlockKey).trans
    (key_realPairBlocks_hermitian xs xs')
  rw [realPairLFactor, realPairLFactor, denominator_realLFactor, denominator_realLFactor,
    prod_map_eq_of_perm_map realBlockKey (fun x => x.lFactor.denominator (conj z))
      (fun x y h => by rw [lFactor_eq_of_key_eq h]) H]
  generalize realPairBlocks xs (xs'.map dualBlock) = R
  induction R with
  | nil => simp
  | cons y R ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih,
      conj_lFactor_denominator_conjExponent]

/-- The `ε`-factor half of the conjugation of the pair factors, for parameters stable under
`realHermitianBlock` up to order. -/
theorem conj_realPairEpsilon_hermitian {xs ys xs' ys' : List RealBlock}
    (hy : ys.Perm (xs.map realHermitianBlock)) (hy' : ys'.Perm (xs'.map realHermitianBlock))
    (a : ℝˣ) (C : NNReal) (hC : 0 < C) (z : ℂ) :
    conj (realPairEpsilon ys' (ys.map dualBlock) a C hC (conj z) : ℂ) =
      (xs.map realBlockSign).prod ^ realRank xs' *
        (xs'.map realBlockSign).prod ^ realRank xs *
          (realPairEpsilon xs (xs'.map dualBlock) a C hC z : ℂ) := by
  have H := ((realPairBlocks_perm hy' (hy.map dualBlock)).map realBlockKey).trans
    (key_realPairBlocks_hermitian xs xs')
  rw [realPairEpsilon, realPairEpsilon, coe_realEpsilon_eq_prod, coe_realEpsilon_eq_prod,
    prod_map_eq_of_perm_map realBlockKey (fun x => (x.epsilon a C hC (conj z) : ℂ))
      (fun x y h => coe_epsilon_eq_of_key_eq h a C hC (conj z)) H,
    ← prod_sign_realPairBlocks]
  generalize realPairBlocks xs (xs'.map dualBlock) = R
  induction R with
  | nil => simp
  | cons y R ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih, conj_epsilon_conjExponent]
    ring

end Langlands.Archimedean.RealUnitary

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.LocalFactor.Archimedean Langlands.Archimedean Langlands.Archimedean.RealUnitary
open Langlands.Global.RankinSelbergGlobal.RealLocalJacquet

/-- The scalar by which `-1` acts on a block with a real Langlands parameter `ds` is the product
of the signs `det x(-1)` of the blocks `x` of `ds`. -/
theorem centralSign_eq_of_isRealLanglandsParameter {n : ℕ} {b : Block ℝ n}
    {ds : List RealBlock} (hp : IsRealLanglandsParameter b ds) {c : ℂ}
    (hc : ∀ v, b.gkRep (-1) v = c • v) :
    c = (ds.map realBlockSign).prod := by
  obtain ⟨hn, -, -, A, hA0, hA⟩ := hp
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra H
    push Not at H
    exact hA0 (LinearMap.ext H)
  have e := hA.map_realStandardRep (-1) v
  rw [realStandardRep_neg_one, map_smul, hc] at e
  have hμ := smul_left_injective ℂ hv e
  subst hn
  rw [← hμ, Fin.prod_univ_eq_prod_range (fun i => realPositionCharacter ds i (-1)),
    prod_range_realPositionCharacter_neg_one]

/-- The real Langlands parameter of an irreducible admissible unitarizable block is stable under
`realHermitianBlock` up to order, given `RealUnitaryLanglandsParameterHermitianStatement`. -/
theorem perm_realHermitianBlock_of_unitarizable
    (hH : RealUnitaryLanglandsParameterHermitianStatement.{0}) {n : ℕ} {b : Block ℝ n}
    (hb : b.IsIrreducibleAdmissible) (hu : IsRealUnitarizableGKModule n b.gkRep b.gkLie)
    {ds : List RealBlock} (hd : IsRealLanglandsParameter b ds) :
    ds.Perm (ds.map realHermitianBlock) := by
  obtain ⟨hdn, hdo, hdw, A, hA0, hA⟩ := hd
  exact hH n b.KFinite b.gkRep b.gkLie ds A
    (isRealGKModule_kFinite b.space b.smooth (fun k _ => b.translate k) b.derivative)
    hb.1 hb.2 hu hdn hdo hdw hA0 hA

/-- The real half of `UnitaryPairFactorConjugationStatement`, from the uniqueness of the
Langlands data and the Hermitian symmetry of unitarizable parameters of `GL_n(ℝ)`. -/
theorem unitaryPairFactorConjugationFor_real_of
    (hU : RealLanglandsQuotientUniqueStatement.{0})
    (hH : RealUnitaryLanglandsParameterHermitianStatement.{0}) :
    UnitaryPairFactorConjugationFor ℝ realParameterSystem := by
  intro a n t b b' hb hUb hb' hUb' c c' hc hc' xs ys xs' ys' hxs hys hxs' hys' z
  change List RealBlock at xs ys xs' ys'
  have hyx : ys.Perm xs := realLanglandsParameter_perm_of_unique hU hb hys hxs
  have hyx' : ys'.Perm xs' := realLanglandsParameter_perm_of_unique hU hb' hys' hxs'
  have hcx := centralSign_eq_of_isRealLanglandsParameter hxs hc
  have hcx' := centralSign_eq_of_isRealLanglandsParameter hxs' hc'
  have hxh := perm_realHermitianBlock_of_unitarizable hH hb hUb hxs
  have hxh' := perm_realHermitianBlock_of_unitarizable hH hb' hUb' hxs'
  have hn : realRank xs = n := hxs.1
  have hn' : realRank xs' = t := hxs'.1
  refine ⟨conj_realPairLFactor_hermitian (hyx.trans hxh) (hyx'.trans hxh') z, ?_⟩
  have e := conj_realPairEpsilon_hermitian (hyx.trans hxh) (hyx'.trans hxh') a
    (NNReal.sqrt ‖(a : ℝ)‖₊) (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)) z
  rw [hn, hn', ← hcx, ← hcx'] at e
  exact e

end Langlands.NormalizedIntertwining.Archimedean
