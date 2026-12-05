import Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl
import Langlands.Covering.KazhdanPatterson.KPSimpleLaurent
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFactors
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl
import Langlands.Representation.Plancherel.LocalFieldUnits
import Langlands.Representation.Whittaker.Iwasawa

/-! # Root data of exceptional Kazhdan–Patterson characters -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation permutationInversions)
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section AbsoluteValue

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- An integral power of the absolute value character is trivial on integral units. -/
theorem kpAbsoluteValueCharacter_zpow_apply_unit (k : ℤ) {a : Fˣ} (ha : a ∈ FML.unitGroup F) :
    (kpAbsoluteValueCharacter F ^ k) a = 1 := by
  apply Units.ext
  rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, kpAbsoluteValueCharacter_apply,
    LocalField.residueNormalizedAbsoluteValue_unit F a ha]
  simp

private theorem one_lt_residueCardinality_real :
    (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
  exact_mod_cast LocalField.residueCardinality_gt_one F

/-- The value of an integral power of the absolute value character at an order-one
    element, as a power of the residue cardinality. -/
theorem kpAbsoluteValueCharacter_zpow_apply_of_ord_one {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (k : ℤ) :
    ((kpAbsoluteValueCharacter F ^ k) π : ℂ) =
      (((LocalField.residueCardinality F : ℝ) ^ (-k) : ℝ) : ℂ) := by
  rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, kpAbsoluteValueCharacter_apply,
    LocalField.residueNormalizedAbsoluteValue_of_ord_one F hπ, zpow_neg, ← inv_zpow]
  push_cast
  rfl

/-- The norm of an integral power of the absolute value character at an order-one element. -/
theorem norm_kpAbsoluteValueCharacter_zpow_apply_of_ord_one {π : Fˣ}
    (hπ : FML.ord F (π : F) = 1) (k : ℤ) :
    ‖((kpAbsoluteValueCharacter F ^ k) π : ℂ)‖ = (LocalField.residueCardinality F : ℝ) ^ (-k) := by
  rw [kpAbsoluteValueCharacter_zpow_apply_of_ord_one hπ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zpow_pos (zero_lt_one.trans one_lt_residueCardinality_real) _)]

/-- Distinct integral powers of the absolute value character are distinct characters. -/
theorem kpAbsoluteValueCharacter_zpow_injective :
    Function.Injective (fun k : ℤ => kpAbsoluteValueCharacter F ^ k) := by
  intro k l h
  let u : Fˣ := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  have hu : FML.ord F (u : F) = 1 := LocalField.ord_uniformizer F
  have h' := congrArg (fun χ : Fˣ →* ℂˣ => ‖(χ u : ℂ)‖) h
  simp only [norm_kpAbsoluteValueCharacter_zpow_apply_of_ord_one hu] at h'
  have hq := one_lt_residueCardinality_real (F := F)
  exact neg_injective (zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne' h')

/-- The reciprocal Tate factor of an integral power of the absolute value character. -/
theorem kpInverseTateFactor_kpAbsoluteValueCharacter_zpow (π : Fˣ) (k : ℤ) :
    kpInverseTateFactor π (kpAbsoluteValueCharacter F ^ k) =
      1 - ((kpAbsoluteValueCharacter F ^ k) π : ℂ) := by
  unfold kpInverseTateFactor
  split_ifs with h
  · rfl
  · exact absurd (fun a ha => kpAbsoluteValueCharacter_zpow_apply_unit k ha) h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The reciprocal Tate factor of the trivial character vanishes. -/
theorem kpInverseTateFactor_one (π : Fˣ) : kpInverseTateFactor π (1 : Fˣ →* ℂˣ) = 0 := by
  unfold kpInverseTateFactor
  split_ifs with h
  · simp
  · exact absurd (fun _ _ => rfl) h

/-- The reciprocal Tate factor of a nonzero power of the absolute value character is
    nonzero at an order-one element. -/
theorem kpInverseTateFactor_kpAbsoluteValueCharacter_zpow_ne_zero {π : Fˣ}
    (hπ : FML.ord F (π : F) = 1) {k : ℤ} (hk : k ≠ 0) :
    kpInverseTateFactor π (kpAbsoluteValueCharacter F ^ k) ≠ 0 := by
  rw [kpInverseTateFactor_kpAbsoluteValueCharacter_zpow, sub_ne_zero]
  intro h
  have h' := congrArg norm h
  rw [norm_one, norm_kpAbsoluteValueCharacter_zpow_apply_of_ord_one hπ] at h'
  have hq := one_lt_residueCardinality_real (F := F)
  exact hk (neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (zero_lt_one.trans hq).le hq.ne').mp h'.symm))

end AbsoluteValue

section RootData

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ)

/-- A torus central character whose root characters are the powers
    `|·|^{e(j) - e(i)}` of the absolute value, for an injective exponent function `e`,
    is regular. -/
theorem isKPRegular_of_rootPowerCharacter_eq_zpow (e : Fin r → ℤ) (he : Function.Injective e)
    (hω : ∀ i j, kpRootPowerCharacter σ H c n hA hσ ω i j =
      kpAbsoluteValueCharacter F ^ (e j - e i)) :
    IsKPRegular σ ω := by
  intro w g hg hw heq
  apply hw
  have h1 (i j : Fin r) : e (w.symm j) - e (w.symm i) = e j - e i := by
    apply kpAbsoluteValueCharacter_zpow_injective (F := F)
    change kpAbsoluteValueCharacter F ^ (e (w.symm j) - e (w.symm i)) =
      kpAbsoluteValueCharacter F ^ (e j - e i)
    rw [← hω, ← hω, ← kpRootPowerCharacter_weylTwist σ H c n hA hσ hg, heq]
  have hsum : ∑ j, (e (w.symm j) - e j) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp w.symm e, sub_self]
  have hd (i : Fin r) : e (w.symm i) = e i := by
    have hc : ∑ j : Fin r, (e (w.symm j) - e j) = ∑ _j : Fin r, (e (w.symm i) - e i) :=
      Finset.sum_congr rfl fun j _ => by linarith [h1 i j]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    have hr : (r : ℤ) ≠ 0 := by
      have := i.pos
      omega
    have hz := (mul_eq_zero.mp hc.symm).resolve_left hr
    linarith
  refine Equiv.ext fun i => ?_
  apply he
  simpa using (hd (w i)).symm

/-- The root characters of a Weyl twist of an exceptional character. -/
theorem kpRootPowerCharacter_kpWeylTwist_of_isKPExceptionalCharacter
    (hω : IsKPExceptionalCharacter σ H c hA hσ ω) {v : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = permutation r F v) (i j : Fin r) :
    kpRootPowerCharacter σ H c n hA hσ (kpWeylTwist σ hg ω) i j =
      kpAbsoluteValueCharacter F ^ (((v.symm j).val : ℤ) - (v.symm i).val) := by
  rw [kpRootPowerCharacter_weylTwist σ H c n hA hσ hg,
    kpRootPowerCharacter_exceptional σ H c hA hσ ω hω]

/-- Kazhdan–Patterson, p. 71: an exceptional character is regular. -/
theorem isKPRegular_of_isKPExceptionalCharacter (hω : IsKPExceptionalCharacter σ H c hA hσ ω) :
    IsKPRegular σ ω :=
  isKPRegular_of_rootPowerCharacter_eq_zpow σ H c hA hσ ω (fun i => (i.val : ℤ))
    (fun i j h => Fin.ext (by simp only at h; exact_mod_cast h)) (kpRootPowerCharacter_exceptional σ H c hA hσ ω hω)

/-- Every Weyl twist of an exceptional character is regular. -/
theorem isKPRegular_kpWeylTwist_of_isKPExceptionalCharacter
    (hω : IsKPExceptionalCharacter σ H c hA hσ ω) {v : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = permutation r F v) :
    IsKPRegular σ (kpWeylTwist σ hg ω) :=
  isKPRegular_of_rootPowerCharacter_eq_zpow σ H c hA hσ (kpWeylTwist σ hg ω)
    (fun i => ((v.symm i).val : ℤ))
    (fun i j h => v.symm.injective (Fin.ext (by simp only at h; exact_mod_cast h)))
    (kpRootPowerCharacter_kpWeylTwist_of_isKPExceptionalCharacter σ H c hA hσ ω hω hg)

/-- At an exceptional character the positive root characters have norm less than one at
    an order-one element: every permutation satisfies the convergence hypothesis of the
    standard intertwining integral. -/
theorem norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter
    (hω : IsKPExceptionalCharacter σ H c hA hσ ω) {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    {i j : Fin r} (hij : i < j) :
    ‖(kpRootPowerCharacter σ H c n hA hσ ω i j π : ℂ)‖ < 1 := by
  rw [kpRootPowerCharacter_exceptional σ H c hA hσ ω hω,
    norm_kpAbsoluteValueCharacter_zpow_apply_of_ord_one hπ]
  apply zpow_lt_one_of_neg₀ one_lt_residueCardinality_real
  have : i.val < j.val := hij
  omega

/-- If the root characters are the powers `|·|^{e(j) - e(i)}` for an injective `e`,
    every regularizing product of reciprocal Tate factors is nonzero at an order-one
    element. -/
theorem kpIntertwiningRegularizingFactor_ne_zero_of_rootPowerCharacter_eq_zpow
    (e : Fin r → ℤ) (he : Function.Injective e)
    (hω : ∀ i j, kpRootPowerCharacter σ H c n hA hσ ω i j =
      kpAbsoluteValueCharacter F ^ (e j - e i))
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (w : Equiv.Perm (Fin r)) :
    kpIntertwiningRegularizingFactor π w (kpRootPowerCharacter σ H c n hA hσ ω) ≠ 0 := by
  unfold kpIntertwiningRegularizingFactor
  rw [Finset.prod_ne_zero_iff]
  intro ij hij
  have hlt := ((GeneralLinear.mem_permutationInversions_iff _ _ _).mp hij).1
  rw [hω]
  apply kpInverseTateFactor_kpAbsoluteValueCharacter_zpow_ne_zero hπ
  intro h0
  exact hlt.ne (he (by linarith)).symm

/-- At every Weyl twist of an exceptional character, every regularizing product of
    reciprocal Tate factors is nonzero at an order-one element. -/
theorem kpIntertwiningRegularizingFactor_kpWeylTwist_ne_zero_of_isKPExceptionalCharacter
    (hω : IsKPExceptionalCharacter σ H c hA hσ ω) {v : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = permutation r F v) {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (w : Equiv.Perm (Fin r)) :
    kpIntertwiningRegularizingFactor π w
      (kpRootPowerCharacter σ H c n hA hσ (kpWeylTwist σ hg ω)) ≠ 0 :=
  kpIntertwiningRegularizingFactor_ne_zero_of_rootPowerCharacter_eq_zpow σ H c hA hσ
    (kpWeylTwist σ hg ω) (fun i => ((v.symm i).val : ℤ))
    (fun i j h => v.symm.injective (Fin.ext (by simp only at h; exact_mod_cast h)))
    (kpRootPowerCharacter_kpWeylTwist_of_isKPExceptionalCharacter σ H c hA hσ ω hω hg) hπ w

/-- At an exceptional character itself, every regularizing product of reciprocal Tate
    factors is nonzero at an order-one element. -/
theorem kpIntertwiningRegularizingFactor_ne_zero_of_isKPExceptionalCharacter
    (hω : IsKPExceptionalCharacter σ H c hA hσ ω) {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (w : Equiv.Perm (Fin r)) :
    kpIntertwiningRegularizingFactor π w (kpRootPowerCharacter σ H c n hA hσ ω) ≠ 0 :=
  kpIntertwiningRegularizingFactor_ne_zero_of_rootPowerCharacter_eq_zpow σ H c hA hσ ω
    (fun i => (i.val : ℤ)) (fun i j h => Fin.ext (by simp only at h; exact_mod_cast h))
    (kpRootPowerCharacter_exceptional σ H c hA hσ ω hω) hπ w

/-- If the root characters are the powers `|·|^{e(j) - e(i)}`, the normalizing denominator
    of a permutation is the product of the reciprocal Tate factors of the powers
    `|·|^{e(j) - e(i) + 1}` over its inversions. -/
theorem kpIntertwiningNormalizingDenominator_eq_prod_of_rootPowerCharacter_eq_zpow
    (e : Fin r → ℤ)
    (hω : ∀ i j, kpRootPowerCharacter σ H c n hA hσ ω i j =
      kpAbsoluteValueCharacter F ^ (e j - e i))
    (π : Fˣ) (w : Equiv.Perm (Fin r)) :
    kpIntertwiningNormalizingDenominator π w (kpRootPowerCharacter σ H c n hA hσ ω) =
      ∏ ij ∈ permutationInversions r w,
        kpInverseTateFactor π (kpAbsoluteValueCharacter F ^ (e ij.2 - e ij.1 + 1)) := by
  unfold kpIntertwiningNormalizingDenominator kpIntertwiningRegularizingFactor
  refine Finset.prod_congr rfl fun ij _ => ?_
  dsimp only
  rw [hω]
  congr 1
  ext a
  simp [zpow_add_one, mul_comm]

/-- If the root characters are the powers `|·|^{e(j) - e(i)}` and some inversion of `w`
    has `e(j) - e(i) = -1`, the normalizing denominator of `w` vanishes. -/
theorem kpIntertwiningNormalizingDenominator_eq_zero_of_rootPowerCharacter_eq_zpow
    (e : Fin r → ℤ)
    (hω : ∀ i j, kpRootPowerCharacter σ H c n hA hσ ω i j =
      kpAbsoluteValueCharacter F ^ (e j - e i))
    (π : Fˣ) (w : Equiv.Perm (Fin r)) {i j : Fin r} (hij : (i, j) ∈ permutationInversions r w)
    (he : e j - e i = -1) :
    kpIntertwiningNormalizingDenominator π w (kpRootPowerCharacter σ H c n hA hσ ω) = 0 := by
  rw [kpIntertwiningNormalizingDenominator_eq_prod_of_rootPowerCharacter_eq_zpow σ H c hA hσ ω e
    hω π w]
  apply Finset.prod_eq_zero hij
  simp only [he, neg_add_cancel]
  exact kpInverseTateFactor_one π

/-- If the root characters are the powers `|·|^{e(j) - e(i)}` and no inversion of `w` has
    `e(j) - e(i) = -1`, the normalizing denominator of `w` is nonzero at an order-one
    element. -/
theorem kpIntertwiningNormalizingDenominator_ne_zero_of_rootPowerCharacter_eq_zpow
    (e : Fin r → ℤ)
    (hω : ∀ i j, kpRootPowerCharacter σ H c n hA hσ ω i j =
      kpAbsoluteValueCharacter F ^ (e j - e i))
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (w : Equiv.Perm (Fin r))
    (he : ∀ ij ∈ permutationInversions r w, e ij.2 - e ij.1 ≠ -1) :
    kpIntertwiningNormalizingDenominator π w (kpRootPowerCharacter σ H c n hA hσ ω) ≠ 0 := by
  rw [kpIntertwiningNormalizingDenominator_eq_prod_of_rootPowerCharacter_eq_zpow σ H c hA hσ ω e
    hω π w, Finset.prod_ne_zero_iff]
  intro ij hij
  apply kpInverseTateFactor_kpAbsoluteValueCharacter_zpow_ne_zero hπ
  have := he ij hij
  omega

/-- At an exceptional character, every normalizing denominator is nonzero at an
    order-one element. -/
theorem kpIntertwiningNormalizingDenominator_ne_zero_of_isKPExceptionalCharacter
    (hω : IsKPExceptionalCharacter σ H c hA hσ ω) {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (w : Equiv.Perm (Fin r)) :
    kpIntertwiningNormalizingDenominator π w (kpRootPowerCharacter σ H c n hA hσ ω) ≠ 0 := by
  apply kpIntertwiningNormalizingDenominator_ne_zero_of_rootPowerCharacter_eq_zpow σ H c hA hσ ω
    (fun i => (i.val : ℤ)) (kpRootPowerCharacter_exceptional σ H c hA hσ ω hω) hπ w
  intro ij hij
  have hlt : ij.1.val < ij.2.val := ((GeneralLinear.mem_permutationInversions_iff _ _ _).mp hij).1
  omega

end RootData

end Langlands.KazhdanPatterson
