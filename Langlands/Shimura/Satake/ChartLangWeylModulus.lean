import Langlands.Global.FiniteCompletionIntegers
import Langlands.Global.CompletionResidueAdic
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.ClassFieldTheory.Local.LocalFieldOrder
import Langlands.Shimura.Satake.ChartLangModulus
import Langlands.Shimura.Satake.ChartLangWeylModulusStatement
import Langlands.Shimura.Unitary.KottwitzTorusLattice
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Order.Interval.Finset.Fin

/-! # Weyl comparison of the Lang determinants -/

noncomputable section

open NumberField IsDedekindDomain WithZero Langlands Langlands.Global.AdelicFunctoriality
open scoped Valued WithZero NNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
variable [IsScalarTower E K A]

local notation "F" => p.adicCompletion ℚ
local notation "Places" => FinitePlacesAbove K p
local notation "q" => (residuePrime p : ℝ)
local instance weylModulusValuativeRel : ValuativeRel F := Global.FiniteCompletion.valuativeRel p
local instance weylModulusLocalField : IsNonarchimedeanLocalField F :=
  Global.FiniteCompletion.isNonarchimedeanLocalField p
local notation "abv" => LocalField.residueNormalizedAbsoluteValue F

private theorem rational_residueCardinality : LocalField.residueCardinality F = residuePrime p := by
  rw [LocalField.residueCardinality, Nat.card_congr (Global.FiniteCompletion.canonicalResidueEquiv p).toEquiv,
    Global.CompletionResidue.card_adicResidueField, asIdeal_eq_span_residuePrime,
    Ideal.absNorm_span_singleton]
  have hn : Algebra.norm ℤ ((residuePrime p : ℕ) : 𝓞 ℚ) = (residuePrime p : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int, Algebra.norm_self]
    simp
  rw [hn, Int.natAbs_natCast]

private theorem rational_absoluteValue_unit (a : Fˣ) (z : ℤ) (ha : Valued.v (a : F) = exp (-z)) :
    abv (a : F) = q ^ (-z) := by
  let w : Valuation F ℤᵐ⁰ := Valued.v
  let _ : w.Compatible := Valuation.Compatible.ofValuation w
  have hv : FML.normalizedMultiplicativeValuation F = Valued.v :=
    valuation_eq_of_isEquiv_of_surjective
      (ValuativeRel.isEquiv (ClassFieldTheory.Local.discreteLocalValuation F) w)
      (ClassFieldTheory.Local.discreteLocalValuation_surjective F)
      (HeightOneSpectrum.valuedAdicCompletion_surjective ℚ p)
  rw [LocalField.residueNormalizedAbsoluteValue_of_ne_zero F a.ne_zero, hv, ha, log_exp,
    rational_residueCardinality]

private theorem prime_pos : 0 < q := by exact_mod_cast Nat.pos_of_ne_zero (residuePrime_ne_zero (p := p))

private theorem real_zpow_sum {ι : Type*} (x : ℝ) (hx : x ≠ 0) (S : Finset ι) (f : ι → ℤ) :
    x ^ (∑ i ∈ S, f i) = ∏ i ∈ S, x ^ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hx, ih]

private theorem upper_prod_perm (g : Fin n → Fin n → ℝ)
    (hs : ∀ i j, g i j = g j i) (h0 : ∀ i j, 0 ≤ g i j) (r : Equiv.Perm (Fin n)) :
    (∏ i, ∏ j ∈ Finset.Ioi i, g (r i) (r j)) = ∏ i, ∏ j ∈ Finset.Ioi i, g i j := by
  classical
  have hsq (r' : Equiv.Perm (Fin n)) :
      (∏ i, ∏ j ∈ Finset.Ioi i, g (r' i) (r' j)) ^ 2 =
        ∏ i, ∏ j ∈ ({i} : Finset (Fin n))ᶜ, g (r' j) (r' i) := by
    rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => g (r' i) (r' j))]
    simp only [pow_two, Finset.prod_mul_distrib]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ =>
      Finset.prod_congr rfl fun j _ => hs (r' i) (r' j))
  have hperm : (∏ i, ∏ j ∈ ({i} : Finset (Fin n))ᶜ, g (r j) (r i)) =
      ∏ i, ∏ j ∈ ({i} : Finset (Fin n))ᶜ, g j i := by
    apply Fintype.prod_equiv r
    intro i
    apply Finset.prod_equiv r
    · intro j
      simp
    · intros
      rfl
  have heq : (∏ i, ∏ j ∈ Finset.Ioi i, g (r i) (r j)) ^ 2 =
      (∏ i, ∏ j ∈ Finset.Ioi i, g i j) ^ 2 := by
    rw [hsq r, hperm]
    exact (hsq (Equiv.refl _)).symm
  have hn (r' : Equiv.Perm (Fin n)) : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, g (r' i) (r' j) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => h0 _ _
  have hn' : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, g i j := hn (Equiv.refl _)
  simpa only [abs_of_nonneg (hn r), abs_of_nonneg hn'] using
    (sq_eq_sq_iff_abs_eq_abs _ _).mp heq

private def denominatorExponent (f : ℕ) (m : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, (f : ℤ) * ((n : ℤ) - 1 - (i.val : ℤ)) * m i

private def numerator (a : Fin n → Fˣ) (f : ℕ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, abv ((a i : F) - (a j : F)) ^ f

private theorem numerator_perm (a : Fin n → Fˣ) (f : ℕ) (r : Equiv.Perm (Fin n)) :
    numerator (a ∘ r) f = numerator a f := by
  unfold numerator
  apply upper_prod_perm (fun i j => abv ((a i : F) - (a j : F)) ^ f)
  · intro i j
    rw [← neg_sub, AbsoluteValue.map_neg]
  · intro i j
    exact pow_nonneg (AbsoluteValue.nonneg _ _) _

private theorem diagonal_product (a : Fin n → Fˣ) (m : Fin n → ℤ) (f : ℕ)
    (ha : ∀ i, Valued.v (a i : F) = exp (-m i)) :
    (∏ i, ∏ j ∈ Finset.Ioi i, abv (1 - (a j : F) / (a i : F)) ^ f) =
      numerator a f * q ^ denominatorExponent f m := by
  have hfactor (i j : Fin n) : abv (1 - (a j : F) / (a i : F)) ^ f =
      abv ((a i : F) - (a j : F)) ^ f * q ^ ((f : ℤ) * m i) := by
    rw [show 1 - (a j : F) / (a i : F) = ((a i : F) - (a j : F)) / (a i : F) by
      rw [sub_div, div_self (a i).ne_zero], map_div₀, div_pow, rational_absoluteValue_unit (a i) _ (ha i),
      ← zpow_natCast (q ^ (-m i)), ← zpow_mul, div_eq_mul_inv, ← zpow_neg]
    congr 2
    ring
  simp only [hfactor, Finset.prod_mul_distrib, numerator, denominatorExponent, Finset.prod_const,
    real_zpow_sum q prime_pos.ne']
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  have hcount : ((Finset.Ioi i).card : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by
    rw [Fin.card_Ioi]
    have := i.isLt
    omega
  rw [← zpow_natCast (q ^ ((f : ℤ) * m i)), ← zpow_mul, hcount]
  congr 1
  ring

private theorem denominatorExponent_weyl (m : localCocharacters E K p n)
    (s : localWeylGroup E K p n) :
    (∑ w, denominatorExponent (inertiaDegree w) (fun i => m.1.1 w ((s.1 w)⁻¹ i))) =
      weylExponent s m + ∑ w, denominatorExponent (inertiaDegree w) (m.1.1 w) := by
  unfold denominatorExponent weylExponent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Fintype.sum_equiv (s.1 w).symm _ _ fun i => ?_
  change _ = (inertiaDegree w : ℤ) * ((((s.1 w)⁻¹ i).val : ℤ) - (s.1 w ((s.1 w)⁻¹ i)).val) *
    m.1.1 w ((s.1 w)⁻¹ i) + (inertiaDegree w : ℤ) * _ * m.1.1 w ((s.1 w)⁻¹ i)
  rw [show (s.1 w) ((s.1 w)⁻¹ i) = i from (s.1 w).apply_symm_apply i]
  change _ = _ + (inertiaDegree w : ℤ) * ((n : ℤ) - 1 - (((s.1 w)⁻¹ i).val : ℤ)) *
    m.1.1 w ((s.1 w)⁻¹ i)
  ring

private theorem diagonal_product_weyl (a : Places → Fin n → Fˣ)
    (m : localCocharacters E K p n) (s : localWeylGroup E K p n)
    (ha : ∀ w i, Valued.v (a w i : F) = exp (-m.1.1 w i)) :
    (∏ w, ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      abv (1 - (a w ((s.1 w)⁻¹ j) : F) / (a w ((s.1 w)⁻¹ i) : F)) ^ inertiaDegree w) =
    q ^ weylExponent s m * (∏ w, ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      abv (1 - (a w j : F) / (a w i : F)) ^ inertiaDegree w) := by
  simp only [diagonal_product _ _ _ (ha _),
    diagonal_product _ _ _ (fun i => ha _ ((s.1 _)⁻¹ i)), Finset.prod_mul_distrib,
    ← real_zpow_sum q prime_pos.ne']
  have hnum (w : Places) : numerator (fun i => a w ((s.1 w)⁻¹ i)) (inertiaDegree w) =
      numerator (a w) (inertiaDegree w) := numerator_perm (a w) _ (s.1 w)⁻¹
  simp only [hnum, denominatorExponent_weyl m s, zpow_add₀ prime_pos.ne']
  ring

/-- The Lang moduli at two regular diagonal points related by a Weyl permutation
have ratio given by the square-root prime normalization. -/
theorem chartLangWeylModulus (c : UnramifiedChart σ p n) (hp : IsUnramifiedAt p K) :
    ChartLangWeylModulusStatement c hp := by
  intro m s t t' a ht ht' hinj ha
  obtain ⟨D, hD, hmod⟩ := chartLangModulus c hp t a ht hinj
  obtain ⟨D', hD', hmod'⟩ := chartLangModulus c hp t' _ ht'
    (fun w => (hinj w).comp (s.1 w)⁻¹.injective)
  refine ⟨D, D', hD, hD', ?_⟩
  have hsq : ((chartBlocksModulus c D' : ℝ≥0) : ℝ) ^ 2 =
      (Real.sqrt q ^ weylExponent s m * ((chartBlocksModulus c D : ℝ≥0) : ℝ)) ^ 2 := by
    rw [hmod', diagonal_product_weyl a m s ha, ← hmod, mul_pow, ← zpow_natCast
      (Real.sqrt q ^ weylExponent s m), ← zpow_mul, mul_comm (weylExponent s m), zpow_mul,
      zpow_natCast, Real.sq_sqrt prime_pos.le]
  have hn : 0 ≤ Real.sqrt q ^ weylExponent s m * ((chartBlocksModulus c D : ℝ≥0) : ℝ) :=
    mul_nonneg (zpow_nonneg (Real.sqrt_nonneg q) _) (NNReal.coe_nonneg _)
  simpa only [abs_of_nonneg (NNReal.coe_nonneg (chartBlocksModulus c D')), abs_of_nonneg hn] using
    (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq

end Langlands.Shimura.KottwitzUnramified.Satake
