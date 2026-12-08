import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacterReductionStatement

/-! # Harish-Chandra's character formula on the multiplier-one Harris group from regularity
and the compact Cartan formula

The statement `HarrisMultiplierOneDiscreteSeriesCharacterStatement` follows from Harish-Chandra's
regularity theorem on `H = ker ν` (`HarrisMultiplierOneRegularCharacterStatement`) and his
character formula on the compact Cartan subgroup in his own normalization
(`HarrisMultiplierOneCompactCartanCharacterStatement`). The proof is a translation of
normalizations: sorting the integral weight `lam + (n - 1)/2` in decreasing order gives the
strictly decreasing weight `ℓ` and the permutation `e`, the half-sum of the positive roots is
`(n - 1)/2 - e`, and the product `∏_{α > 0} (1 - ξ_{-α})` times the character `ξ_{(n-1) - e}`
is the Weyl denominator of the reordered diagonal entries. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

section Weights

/-- A weight with distinct entries becomes strictly decreasing after a permutation of its
coordinates. -/
theorem exists_perm_strictAnti_comp {n : ℕ} (f : Fin n → ℝ) (hf : Function.Injective f) :
    ∃ s : Equiv.Perm (Fin n), StrictAnti (f ∘ s) := by
  refine ⟨Tuple.sort (fun c => -f c), ?_⟩
  have hsm : StrictMono ((fun c => -f c) ∘ Tuple.sort (fun c => -f c)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      (fun i j h => (Tuple.sort _).injective (hf (neg_inj.mp h)))
  intro i j hij
  have := hsm hij
  simp only [Function.comp_apply] at this ⊢
  linarith

/-- The signed count `#{b | i < b} - #{a | a < i}` in `Fin n`. -/
theorem sum_sum_ite_lt_indicator {n : ℕ} (i : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, if a < b then
      ((if i = a then 1 else 0) - (if i = b then 1 else 0) : ℝ) else 0) =
      ((n : ℝ) - 1 - i.val) - i.val := by
  have h : ∀ a b : Fin n, (if a < b then
      ((if i = a then 1 else 0) - (if i = b then 1 else 0) : ℝ) else 0) =
      (if i = a then (if i < b then 1 else 0) else 0) -
        (if i = b then (if a < i then 1 else 0) else 0) := by
    intro a b
    split_ifs <;> simp_all <;> order
  simp only [h, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => if i = a then (if i < b then (1 : ℝ) else 0) else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_boole, Finset.sum_boole, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio,
    Fin.card_Ioi, Fin.card_Iio]
  have hi := i.isLt
  have hz : ((n - 1 - i.val : ℕ) : ℤ) = (n : ℤ) - 1 - i.val := by omega
  have hr : ((n - 1 - i.val : ℕ) : ℝ) = (n : ℝ) - 1 - i.val := by exact_mod_cast hz
  rw [hr]

variable {I : Type*} [Fintype I] {n : ℕ}

omit [Fintype I] in
/-- If `σ` orders the coordinates of `lam` decreasingly in every block, the half-sum of the
roots positive on `lam` has coordinate `(n - 1)/2 - i` at `σ i`. -/
theorem harrisPositiveHalfSum_apply_perm (lam : I → Fin n → ℝ) (σ : I → Equiv.Perm (Fin n))
    (hσ : ∀ τ i j, lam τ (σ τ j) < lam τ (σ τ i) ↔ i < j) (τ : I) (i : Fin n) :
    harrisPositiveHalfSum lam τ (σ τ i) = ((n : ℝ) - 1) / 2 - i.val := by
  unfold harrisPositiveHalfSum
  have hre : (∑ a, ∑ b, if lam τ b < lam τ a then
      ((if σ τ i = a then 1 else 0) - (if σ τ i = b then 1 else 0) : ℝ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if a < b then
        ((if i = a then 1 else 0) - (if i = b then 1 else 0) : ℝ) else 0 := by
    refine Fintype.sum_equiv (σ τ).symm _ _ fun a => ?_
    refine Fintype.sum_equiv (σ τ).symm _ _ fun b => ?_
    simp only [← hσ τ, Equiv.apply_symm_apply, Equiv.eq_symm_apply]
  rw [hre, sum_sum_ite_lt_indicator]
  ring

/-- `∏_{i < j} (1 - y_j / y_i) · ∏_i y_i ^ (n - 1 - i) = ∏_{i < j} (y_i - y_j)`. -/
theorem prod_ite_lt_one_sub_div_mul_zpow (y : Fin n → ℂ) (hy : ∀ i, y i ≠ 0) :
    (∏ i, ∏ j, if i < j then 1 - y j / y i else 1) * ∏ i, y i ^ ((n : ℤ) - 1 - i.val) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hz : (n : ℤ) - 1 - i.val = ((n - 1 - i.val : ℕ) : ℤ) := by omega
  rw [hz, zpow_natCast, ← Finset.prod_filter, Finset.filter_lt_eq_Ioi, ← Fin.card_Ioi,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (hy i)]

/-- Inverting every permutation does not change the product of their signs. -/
theorem harrisWeylSign_symm (R : Type*) [CommRing R] (p : I → Equiv.Perm (Fin n)) :
    harrisWeylSign R (fun τ => (p τ).symm) = harrisWeylSign R p := by
  simp [harrisWeylSign, Equiv.Perm.sign_symm]

/-- Translation of Harish-Chandra's normalization of the compact Cartan formula into the
Weyl-denominator normalization: with `b = lam + (n - 1)/2` integral and `σ` ordering `lam`
decreasingly in every block, the signed sum of the characters `ξ_{k lam - δ}` over the
signature subgroup divided by `∏_{α > 0} (1 - ξ_{-α})` is the sign of `σ` times the
signature-subgroup alternant of `∏ y_{σ i} ^ b_{σ i}` divided by the Weyl denominator. -/
theorem harrisCompactCartanCharacter_eq_alternant_div (dI : I) (hn : 0 < n)
    (lam : I → Fin n → ℝ) (b : I → Fin n → ℤ) (σ : I → Equiv.Perm (Fin n))
    (hb : ∀ τ c, (b τ c : ℝ) = lam τ c + ((n : ℝ) - 1) / 2)
    (hσ : ∀ τ i j, lam τ (σ τ j) < lam τ (σ τ i) ↔ i < j)
    (d : I → Fin n → ℂ) (hd0 : ∀ τ c, d τ c ≠ 0) (hd : ∀ τ, Function.Injective (d τ)) :
    (∑ k : harrisSignatureWeylSubgroup dI hn, harrisWeylSign ℂ k.val *
        harrisTorusCharacter
          (fun τ c => lam τ ((k.val τ).symm c) - harrisPositiveHalfSum lam τ c) d) /
      harrisPositiveRootProduct lam d =
    harrisWeylSign ℂ (fun τ => (σ τ).symm) *
      (harrisSignatureWeylAlternant dI hn
          (fun y => ∏ τ, ∏ i, y τ ((σ τ).symm.symm i) ^ b τ (σ τ i)) d /
        harrisWeylDenominator d) := by
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = ∏ τ, ∏ i : Fin n, d τ (σ τ i) ^ ((n : ℤ) - 1 - i.val) :=
    ⟨_, rfl⟩
  have hM0 : M ≠ 0 := by
    rw [hM]
    exact Finset.prod_ne_zero_iff.mpr fun τ _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
      zpow_ne_zero _ (hd0 τ _)
  have htorus : ∀ k : I → Equiv.Perm (Fin n),
      harrisTorusCharacter (fun τ c => lam τ ((k τ).symm c) - harrisPositiveHalfSum lam τ c) d =
        (∏ τ, ∏ c, d τ (k τ c) ^ b τ c) / M := by
    intro k
    unfold harrisTorusCharacter
    rw [hM, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    calc (∏ c, d τ c ^ ((lam τ ((k τ).symm c) - harrisPositiveHalfSum lam τ c : ℝ) : ℂ))
        = ∏ i, d τ (σ τ i) ^
            ((lam τ ((k τ).symm (σ τ i)) - harrisPositiveHalfSum lam τ (σ τ i) : ℝ) : ℂ) :=
          (Equiv.prod_comp (σ τ)
            (fun c => d τ c ^ ((lam τ ((k τ).symm c) - harrisPositiveHalfSum lam τ c : ℝ) : ℂ))).symm
      _ = ∏ i, d τ (σ τ i) ^ b τ ((k τ).symm (σ τ i)) /
            d τ (σ τ i) ^ ((n : ℤ) - 1 - i.val) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hexp : ((lam τ ((k τ).symm (σ τ i)) - harrisPositiveHalfSum lam τ (σ τ i) : ℝ) : ℂ)
              = (((b τ ((k τ).symm (σ τ i)) - ((n : ℤ) - 1 - i.val)) : ℤ) : ℂ) := by
            rw [← Complex.ofReal_intCast]
            congr 1
            rw [harrisPositiveHalfSum_apply_perm lam σ hσ]
            push_cast
            rw [hb]
            ring
          rw [hexp, Complex.cpow_intCast, zpow_sub₀ (hd0 τ _)]
      _ = (∏ i, d τ (σ τ i) ^ b τ ((k τ).symm (σ τ i))) /
            ∏ i : Fin n, d τ (σ τ i) ^ ((n : ℤ) - 1 - i.val) := Finset.prod_div_distrib _ _
      _ = (∏ c, d τ (k τ c) ^ b τ c) /
            ∏ i : Fin n, d τ (σ τ i) ^ ((n : ℤ) - 1 - i.val) := by
          congr 1
          rw [Equiv.prod_comp (σ τ) (fun c => d τ c ^ b τ ((k τ).symm c))]
          exact (Fintype.prod_equiv (k τ) _ _ fun c => by simp).symm
  have hRP : harrisPositiveRootProduct lam d * M =
      harrisWeylDenominator (fun τ j => d τ (σ τ j)) := by
    rw [harrisWeylDenominator_eq_prod, harrisPositiveRootProduct, hM, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← prod_ite_lt_one_sub_div_mul_zpow (fun i => d τ (σ τ i)) (fun i => hd0 τ _)]
    congr 1
    refine Fintype.prod_equiv (σ τ).symm _ _ fun a => ?_
    refine Fintype.prod_equiv (σ τ).symm _ _ fun c => ?_
    simp only [← hσ τ, Equiv.apply_symm_apply]
  have hsum : (∑ k : harrisSignatureWeylSubgroup dI hn,
        harrisWeylSign ℂ k.val * ∏ τ, ∏ c, d τ (k.val τ c) ^ b τ c) =
      harrisSignatureWeylAlternant dI hn
        (fun y => ∏ τ, ∏ i, y τ ((σ τ).symm.symm i) ^ b τ (σ τ i)) d := by
    unfold harrisSignatureWeylAlternant
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun k => ?_
    have hk : ((Equiv.inv (harrisSignatureWeylSubgroup dI hn) k).val) =
        fun τ => (k.val τ).symm := by
      funext τ
      simp [Equiv.Perm.inv_def]
    rw [hk, harrisWeylSign_symm]
    congr 1
    refine Finset.prod_congr rfl fun τ _ => ?_
    simp only [Equiv.symm_symm]
    exact (Equiv.prod_comp (σ τ) (fun c => d τ (k.val τ c) ^ b τ c)).symm
  have hV0 := harrisWeylDenominator_ne_zero hd
  have hss := harrisWeylSign_mul_self (R := ℂ) σ
  have hs0 : harrisWeylSign ℂ σ ≠ 0 := left_ne_zero_of_mul_eq_one hss
  simp_rw [htorus, mul_div_assoc']
  rw [← Finset.sum_div, div_div, mul_comm M, hRP, harrisWeylDenominator_perm, hsum,
    harrisWeylSign_symm, div_eq_div_iff (mul_ne_zero hs0 hV0) hV0]
  linear_combination
    (-(harrisSignatureWeylAlternant dI hn
      (fun y => ∏ τ, ∏ i, y τ ((σ τ).symm.symm i) ^ b τ (σ τ i)) d *
        harrisWeylDenominator d)) * hss

end Weights

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Harish-Chandra's discrete-series character formula on the multiplier-one Harris group
follows from his regularity theorem on that group and his formula on the compact Cartan
subgroup in his own normalization. -/
theorem harrisMultiplierOneDiscreteSeriesCharacterReduction :
    HarrisMultiplierOneDiscreteSeriesCharacterReductionStatement.{u,v,w,h} D C := by
  intro hA hB χ μ hμ P hP hχ S hK hL hirr ν hν
  obtain ⟨lam, hinj, hint, hperm, hchar⟩ := hB χ μ hμ P hP hχ S hK hL hirr ν hν
  obtain ⟨Ψ, hΨ⟩ := hA χ μ hμ P hP.1 hχ S hK hL hirr
  choose m hm using hint
  choose σ hσanti using fun τ => exists_perm_strictAnti_comp (lam τ) (hinj τ)
  have hσ : ∀ τ i j, lam τ (σ τ j) < lam τ (σ τ i) ↔ i < j :=
    fun τ i j => StrictAnti.lt_iff_gt (f := lam τ ∘ σ τ) (hσanti τ)
  obtain ⟨b, hbdef⟩ : ∃ b : (E →+* ℝ) → Fin n → ℤ,
      b = fun τ c => m τ c + ((n : ℤ) - 1 - c.val) := ⟨_, rfl⟩
  have hb : ∀ τ c, (b τ c : ℝ) = lam τ c + ((n : ℝ) - 1) / 2 := by
    intro τ c
    rw [hbdef, hm τ c]
    push_cast
    ring
  refine ⟨Ψ, fun τ => (σ τ).symm, fun τ i => b τ (σ τ i), ?_, ?_, hΨ, ?_⟩
  · intro τ i j hij
    have h1 := hσanti τ hij
    simp only [Function.comp_apply] at h1
    have h2 : (b τ (σ τ j) : ℝ) < b τ (σ τ i) := by
      rw [hb, hb]
      linarith
    exact_mod_cast h2
  · intro τ
    obtain ⟨s, hs⟩ := hperm τ
    refine ⟨(σ τ).symm * s, fun p => ?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    rw [← Complex.ofReal_intCast, hb]
    push_cast
    rw [hs p]
    ring
  · intro g d hd hg
    let : Fintype (E →+* ℝ) := Fintype.ofFinite _
    have key := harrisCompactCartanCharacter_eq_alternant_div C.distinguished
      (Nat.zero_lt_of_lt D.rank_gt_one) lam b σ hb hσ
      (fun τ c => (d τ c : ℂ)) (fun τ c => (d τ c).ne_zero)
      (fun τ x y hxy => hd τ (Units.ext hxy))
    rw [hchar Ψ hΨ g d hd hg, mul_div_assoc, key, mul_assoc]

end Langlands.RealReductive.Bridge
