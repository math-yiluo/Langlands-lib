import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement
import Langlands.Automorphic.DivisionMemberGammaExistsStatement
import Langlands.Automorphic.DivisionMemberGammaLevelStatement
import Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonStatement
import Langlands.Global.FiniteCompletionLocalField
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.LocalField.Normalization.Proof
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The uniform level on `Ω` from local gamma factors and the global comparison

The theorem `divisionOutsideComponentsPlaceLevel_of_gamma` proves
`DivisionOutsideComponentsPlaceLevelStatement` from three propositions: the existence of local
gamma factors (`DivisionMemberGammaExistsStatement`), the local conductor bounds and fixed vectors
at division and split places (`DivisionMemberGammaLevelStatement`), and the comparison of the
products over `Ω` of the local gamma factors of two summands with the same components outside
`Ω` (`DivisionOutsideComponentsGammaComparisonStatement`). The proposition
`DivisionOutsideComponentsPlaceLevelReductionStatement` states this implication, and
`divisionOutsideComponentsPlaceLevelReduction` proves it.

This follows the order argument of the Corollary of Deligne–Kazhdan–Vignéras 1984, B.1.e
(printed p. 81), with the orders of gamma factors in place of the exponents of `ε`-factors. For
`x ≠ 0` a nonzero rational function `R` is `x ^ orderAtZero R` times a function continuous at `0`
and nonzero at `0` (`exists_eval_eq_zpow_orderAtZero_mul`). Comparing the two products along
`X_w = q_w^(-t)`, `t → ∞`, gives `∏_{w ∈ Ω} q_w ^ (o_w - o₁_w) = 1` for the orders `o_w`,
`o₁_w` of the two families (`prod_zpow_orderAtZero_sub_eq_one`). The `ℓ`-adic valuation at a
prime `ℓ` dividing `q_v` then gives `∑_{w ∈ Ω} v_ℓ(q_w) (o_w - o₁_w) = 0`, and the lower bounds
at the other places of `Ω` bound `o_v` above (`le_add_sum_of_sum_mul_sub_eq_zero`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter Topology Polynomial
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.RankinSelberg

/-- A nonzero complex polynomial is `X ^ natTrailingDegree` times a polynomial that does not
vanish at `0`. -/
theorem exists_eq_X_pow_natTrailingDegree_mul {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ p' : ℂ[X], p = X ^ p.natTrailingDegree * p' ∧ p'.eval 0 ≠ 0 := by
  obtain ⟨p', h, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  refine ⟨p', ?_, fun h0 => hnd (dvd_iff_isRoot.2 h0)⟩
  simpa [rootMultiplicity_eq_natTrailingDegree'] using h

/-- Near `0`, a nonzero rational function `R` is `x ^ orderAtZero R` times a function that is
continuous and nonzero at `0`. -/
theorem exists_eval_eq_zpow_orderAtZero_mul {R : RatFunc ℂ} (hR : R ≠ 0) :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ g 0 ≠ 0 ∧
      ∀ x : ℂ, x ≠ 0 → R.eval (RingHom.id ℂ) x = x ^ orderAtZero R * g x := by
  obtain ⟨a, ha, ha0⟩ := exists_eq_X_pow_natTrailingDegree_mul (RatFunc.num_ne_zero hR)
  obtain ⟨b, hb, hb0⟩ := exists_eq_X_pow_natTrailingDegree_mul R.denom_ne_zero
  refine ⟨fun x => a.eval x / b.eval x, ?_, div_ne_zero ha0 hb0, fun x hx => ?_⟩
  · exact a.continuous.continuousAt.div b.continuous.continuousAt hb0
  have e1 : R.num.eval x = x ^ R.num.natTrailingDegree * a.eval x := by
    calc R.num.eval x = (X ^ R.num.natTrailingDegree * a).eval x := congrArg (eval x) ha
      _ = _ := by simp
  have e2 : R.denom.eval x = x ^ R.denom.natTrailingDegree * b.eval x := by
    calc R.denom.eval x = (X ^ R.denom.natTrailingDegree * b).eval x := congrArg (eval x) hb
      _ = _ := by simp
  rw [RatFunc.eval, eval₂_id, eval₂_id, e1, e2, orderAtZero, zpow_sub₀ hx, zpow_natCast,
    zpow_natCast, mul_div_mul_comm]

/-- The spectral point `q^(-t)` tends to `0` as the real parameter `t` tends to `∞`. -/
theorem tendsto_spectralPoint_atTop {q : ℕ} (hq : 1 < q) :
    Tendsto (fun t : ℝ => spectralPoint q (t : ℂ)) atTop (𝓝 0) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h : Tendsto (fun t : ℝ => (q : ℝ) ^ (-t)) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one _ hq').comp tendsto_neg_atTop_atBot
  have h' := (Complex.continuous_ofReal.tendsto 0).comp h
  simp only [Complex.ofReal_zero] at h'
  refine h'.congr fun t => ?_
  simp [Function.comp, spectralPoint_ofReal]

/-- Shifting the real parameter by `1` divides the spectral point by `q`. -/
theorem spectralPoint_add_one (q : ℕ) (hq : 0 < q) (t : ℝ) :
    spectralPoint q ((t + 1 : ℝ) : ℂ) = spectralPoint q (t : ℂ) * (q : ℂ)⁻¹ := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [spectralPoint]
  rw [show -((t + 1 : ℝ) : ℂ) = -(t : ℂ) + (-1) by push_cast; ring, Complex.cpow_add _ _ hq0,
    Complex.cpow_neg_one]

/-- **Orders from a comparison of products of rational functions.** Let `q w > 1` for `w ∈ Ω`,
and let `gam w`, `gam₁ w` be nonzero rational functions such that, for all large real `t`,
`∏_{w ∈ Ω} gam w (q_w^(-t)) = c ∏_{w ∈ Ω} gam₁ w (q_w^(-t))` with `c ≠ 0`. Then
`∏_{w ∈ Ω} q_w ^ (orderAtZero (gam w) - orderAtZero (gam₁ w)) = 1`. -/
theorem prod_zpow_orderAtZero_sub_eq_one {Idx : Type*} (Ω : Finset Idx) (q : Idx → ℕ)
    (hq : ∀ w ∈ Ω, 1 < q w) (gam gam₁ : Idx → RatFunc ℂ) (hgam : ∀ w ∈ Ω, gam w ≠ 0)
    (hgam₁ : ∀ w ∈ Ω, gam₁ w ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ᶠ t : ℝ in atTop,
      ∏ w ∈ Ω, (gam w).eval (RingHom.id ℂ) (spectralPoint (q w) (t : ℂ)) =
        c * ∏ w ∈ Ω, (gam₁ w).eval (RingHom.id ℂ) (spectralPoint (q w) (t : ℂ))) :
    ∏ w ∈ Ω, ((q w : ℚ) ^ (orderAtZero (gam w) - orderAtZero (gam₁ w))) = 1 := by
  classical
  -- local forms of the rational functions near `0`
  have hloc : ∀ (R : Idx → RatFunc ℂ), (∀ w ∈ Ω, R w ≠ 0) → ∃ g : Idx → ℂ → ℂ, ∀ w ∈ Ω,
      ContinuousAt (g w) 0 ∧ g w 0 ≠ 0 ∧
        ∀ x : ℂ, x ≠ 0 → (R w).eval (RingHom.id ℂ) x = x ^ orderAtZero (R w) * g w x := by
    intro R hR
    have : ∀ w, ∃ g : ℂ → ℂ, w ∈ Ω → (ContinuousAt g 0 ∧ g 0 ≠ 0 ∧
        ∀ x : ℂ, x ≠ 0 → (R w).eval (RingHom.id ℂ) x = x ^ orderAtZero (R w) * g x) := by
      intro w
      by_cases hw : w ∈ Ω
      · obtain ⟨g, hg⟩ := exists_eval_eq_zpow_orderAtZero_mul (hR w hw)
        exact ⟨g, fun _ => hg⟩
      · exact ⟨0, fun h => (hw h).elim⟩
    choose g hg using this
    exact ⟨g, fun w hw => hg w hw⟩
  obtain ⟨g, hg⟩ := hloc gam hgam
  obtain ⟨g₁, hg₁⟩ := hloc gam₁ hgam₁
  set X : Idx → ℝ → ℂ := fun w t => spectralPoint (q w) (t : ℂ) with hXdef
  have hX0 : ∀ w ∈ Ω, ∀ t : ℝ, X w t ≠ 0 := fun w hw t =>
    spectralPoint_ne_zero_of_pos (lt_trans zero_lt_one (hq w hw)) _
  have hXt : ∀ w ∈ Ω, Tendsto (X w) atTop (𝓝 0) := fun w hw =>
    tendsto_spectralPoint_atTop (hq w hw)
  -- the factors continuous at `0`
  set G : ℝ → ℂ := fun t => ∏ w ∈ Ω, g w (X w t) with hGdef
  set G₁ : ℝ → ℂ := fun t => ∏ w ∈ Ω, g₁ w (X w t) with hG₁def
  have hGt : Tendsto G atTop (𝓝 (∏ w ∈ Ω, g w 0)) :=
    tendsto_finsetProd _ fun w hw => ((hg w hw).1.tendsto).comp (hXt w hw)
  have hG₁t : Tendsto G₁ atTop (𝓝 (∏ w ∈ Ω, g₁ w 0)) :=
    tendsto_finsetProd _ fun w hw => ((hg₁ w hw).1.tendsto).comp (hXt w hw)
  have hG0 : ∏ w ∈ Ω, g w 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun w hw => (hg w hw).2.1
  have hG₁0 : ∏ w ∈ Ω, g₁ w 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun w hw => (hg₁ w hw).2.1
  -- the power part
  set d : Idx → ℤ := fun w => orderAtZero (gam w) - orderAtZero (gam₁ w) with hddef
  set P : ℝ → ℂ := fun t => ∏ w ∈ Ω, X w t ^ d w with hPdef
  have hP : ∀ᶠ t : ℝ in atTop, P t = c * G₁ t / G t := by
    filter_upwards [h, hGt.eventually_ne hG0] with t ht hGt0
    rw [eq_div_iff hGt0]
    have e : ∀ (R : Idx → RatFunc ℂ) (gR : Idx → ℂ → ℂ), (∀ w ∈ Ω,
        ∀ x : ℂ, x ≠ 0 → (R w).eval (RingHom.id ℂ) x = x ^ orderAtZero (R w) * gR w x) →
        ∏ w ∈ Ω, (R w).eval (RingHom.id ℂ) (X w t) =
          (∏ w ∈ Ω, X w t ^ orderAtZero (R w)) * ∏ w ∈ Ω, gR w (X w t) := by
      intro R gR hR
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w hw => hR w hw _ (hX0 w hw t)
    have e₀ := e gam g fun w hw => (hg w hw).2.2
    have e₁ := e gam₁ g₁ fun w hw => (hg₁ w hw).2.2
    have hsplit : (∏ w ∈ Ω, X w t ^ orderAtZero (gam w)) =
        P t * ∏ w ∈ Ω, X w t ^ orderAtZero (gam₁ w) := by
      simp only [hPdef, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [← zpow_add₀ (hX0 w hw t), hddef]
      ring_nf
    have hne : ∏ w ∈ Ω, X w t ^ orderAtZero (gam₁ w) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun w hw => zpow_ne_zero _ (hX0 w hw t)
    have key : P t * G t * (∏ w ∈ Ω, X w t ^ orderAtZero (gam₁ w)) =
        c * G₁ t * ∏ w ∈ Ω, X w t ^ orderAtZero (gam₁ w) := by
      have := ht
      rw [e₀, e₁, hsplit] at this
      simp only [hGdef, hG₁def]
      linear_combination this
    exact mul_right_cancel₀ hne key
  -- the limit of the power part
  set L : ℂ := c * (∏ w ∈ Ω, g₁ w 0) / ∏ w ∈ Ω, g w 0 with hLdef
  have hL0 : L ≠ 0 := div_ne_zero (mul_ne_zero hc hG₁0) hG0
  have hPt : Tendsto P atTop (𝓝 L) :=
    (((tendsto_const_nhds.mul hG₁t).div hGt hG0)).congr' (hP.mono fun t ht => ht.symm)
  -- the shift by one
  set K : ℂ := ∏ w ∈ Ω, ((q w : ℂ)⁻¹) ^ d w with hKdef
  have hshift : ∀ t : ℝ, P (t + 1) = P t * K := by
    intro t
    simp only [hPdef, hKdef, hXdef, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [spectralPoint_add_one _ (lt_trans zero_lt_one (hq w hw)), mul_zpow]
  have h1 : Tendsto (fun t => P (t + 1)) atTop (𝓝 L) :=
    hPt.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have h2 : Tendsto (fun t => P (t + 1)) atTop (𝓝 (L * K)) := by
    simp only [hshift]
    exact hPt.mul_const K
  have hLK : L * K = L := tendsto_nhds_unique h2 h1
  have hK : K = 1 := by
    have := hLK
    rw [mul_eq_left₀ hL0] at this
    exact this
  -- back to rationals
  have hK' : (∏ w ∈ Ω, (q w : ℂ) ^ d w) = 1 := by
    have : K = (∏ w ∈ Ω, (q w : ℂ) ^ d w)⁻¹ := by
      simp only [hKdef, inv_zpow, Finset.prod_inv_distrib]
    rw [this] at hK
    exact inv_eq_one.1 hK
  have hcast : ((∏ w ∈ Ω, ((q w : ℚ) ^ d w) : ℚ) : ℂ) = ∏ w ∈ Ω, (q w : ℂ) ^ d w := by
    push_cast
    rfl
  have := hcast.trans hK'
  exact_mod_cast this

/-- The `ℓ`-adic valuation of a product of integer powers of positive integers. -/
theorem sum_zpow_padicValNat_eq_zero {Idx : Type*} (Ω : Finset Idx) (q : Idx → ℕ)
    (hq : ∀ w ∈ Ω, q w ≠ 0) (d : Idx → ℤ) (ℓ : ℕ) [Fact ℓ.Prime]
    (h : ∏ w ∈ Ω, ((q w : ℚ) ^ d w) = 1) :
    ∑ w ∈ Ω, (padicValNat ℓ (q w) : ℤ) * d w = 0 := by
  classical
  have hval : ∀ s ⊆ Ω, padicValRat ℓ (∏ w ∈ s, ((q w : ℚ) ^ d w)) =
      ∑ w ∈ s, (padicValNat ℓ (q w) : ℤ) * d w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hs
      have hqa : (q a : ℚ) ≠ 0 := by exact_mod_cast hq a (hs (Finset.mem_insert_self a s))
      have hprod : ∏ w ∈ s, ((q w : ℚ) ^ d w) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w hw =>
        zpow_ne_zero _ (by exact_mod_cast hq w (hs (Finset.mem_insert_of_mem hw)))
      rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValRat.mul (zpow_ne_zero _ hqa) hprod,
        ih (fun w hw => hs (Finset.mem_insert_of_mem hw)), padicValRat.zpow, padicValRat.of_nat]
      ring
  have := hval Ω subset_rfl
  rw [h, padicValRat.one] at this
  exact this.symm

/-- **The order bound at `v`.** Let `e w ≥ 0` on `Ω` with `e v ≥ 1`, and let `o w ≥ c w` and
`o₁ w ≥ c w` on `Ω`. If `∑_{w ∈ Ω} e w (o w - o₁ w) = 0`, then
`o v ≤ o₁ v + ∑_{w ∈ Ω \ {v}} e w (o₁ w - c w)`. -/
theorem le_add_sum_of_sum_mul_sub_eq_zero {Idx : Type*} [DecidableEq Idx] (Ω : Finset Idx) {v : Idx}
    (hv : v ∈ Ω) (e o o₁ c : Idx → ℤ) (he : ∀ w ∈ Ω, 0 ≤ e w) (hev : 1 ≤ e v)
    (ho : ∀ w ∈ Ω, c w ≤ o w) (ho₁ : ∀ w ∈ Ω, c w ≤ o₁ w)
    (h : ∑ w ∈ Ω, e w * (o w - o₁ w) = 0) :
    o v ≤ o₁ v + ∑ w ∈ Ω.erase v, e w * (o₁ w - c w) := by
  rw [← Finset.add_sum_erase _ _ hv] at h
  have hle : ∑ w ∈ Ω.erase v, e w * (c w - o₁ w) ≤ ∑ w ∈ Ω.erase v, e w * (o w - o₁ w) :=
    Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
      (by linarith [ho w (Finset.mem_of_mem_erase hw)]) (he w (Finset.mem_of_mem_erase hw))
  have hS : 0 ≤ ∑ w ∈ Ω.erase v, e w * (o₁ w - c w) :=
    Finset.sum_nonneg fun w hw => mul_nonneg (he w (Finset.mem_of_mem_erase hw))
      (by linarith [ho₁ w (Finset.mem_of_mem_erase hw)])
  have hneg : ∑ w ∈ Ω.erase v, e w * (c w - o₁ w) =
      -∑ w ∈ Ω.erase v, e w * (o₁ w - c w) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hneg] at hle
  set S := ∑ w ∈ Ω.erase v, e w * (o₁ w - c w)
  have hmain : e v * (o v - o₁ v) ≤ S := by linarith
  by_cases hpos : o v - o₁ v ≤ 0
  · linarith
  · nlinarith

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance divisionGammaUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance divisionGammaUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

/-- **The uniform level at one place of `Ω` from local gamma factors** (after
Deligne–Kazhdan–Vignéras 1984, B.1.e, Lemma and Corollary). The existence of local gamma factors
(`DivisionMemberGammaExistsStatement`), the local conductor bounds and fixed vectors
(`DivisionMemberGammaLevelStatement`) and the comparison of the products over `Ω` of the local
gamma factors (`DivisionOutsideComponentsGammaComparisonStatement`) imply
`DivisionOutsideComponentsPlaceLevelStatement`. -/
theorem divisionOutsideComponentsPlaceLevel_of_gamma
    (hex : DivisionMemberGammaExistsStatement) (hlev : DivisionMemberGammaLevelStatement)
    (hcmp : DivisionOutsideComponentsGammaComparisonStatement) :
    DivisionOutsideComponentsPlaceLevelStatement := by
  intro E _ _ r A _ _ _ hcen hrank hdiv hG' Ω hΩ s χ H _ _ _ σ hσ v hv
  classical
  -- additive characters and residue cardinalities at the finite places
  let ψ : ∀ w : Langlands.Global.FinitePlace E,
      UnitaryAdditiveCharacter (FiniteCompletion E w) := fun w =>
    letI := FiniteCompletion.valuativeRel w
    haveI := FiniteCompletion.isNonarchimedeanLocalField w
    Classical.choice (nonempty_unitaryAdditiveCharacter (FiniteCompletion E w))
  let q : Langlands.Global.FinitePlace E → ℕ := fun w =>
    (CompletionPadic.topologicalData w).residueCardinality
  have hq : ∀ w, 1 < q w := fun w =>
    Langlands.PadicField.TopologicalData.residueCardinality_gt_one _
  -- without a member, any open subgroup works
  by_cases hM : ∃ T₁, IsOutsideComponentsMember hG' Ω s χ σ T₁
  swap
  · exact ⟨⊤, isOpen_univ, fun T hT hχT hσT => (hM ⟨T, hT, hχT, hσT⟩).elim⟩
  -- `Exists.elim` rather than `obtain`: destructuring with `rcases` here exceeds the default
  -- heartbeat limit.
  refine hM.elim fun T₁ hT₁ => ?_
  -- gamma factors of a reference member and the lower bounds on `Ω`
  choose gam₁ hgam₁0 hgam₁ using fun w => hex E r A hcen hrank hdiv hG' w (ψ w) T₁ hT₁.1
  have hlow := fun w (hw : w ∈ Ω) => (hlev E r A hcen hrank hdiv hG' w (hΩ w hw) (ψ w)).1
  choose! cl hcl using hlow
  -- the weights `v_ℓ(q_w)` for a prime `ℓ` dividing `q_v`
  let ℓ := (q v).minFac
  have : Fact ℓ.Prime := ⟨Nat.minFac_prime (hq v).ne'⟩
  let e : Langlands.Global.FinitePlace E → ℤ := fun w => (padicValNat ℓ (q w) : ℤ)
  have hev : 1 ≤ e v := by
    have : 1 ≤ padicValNat ℓ (q v) :=
      one_le_padicValNat_of_dvd (lt_trans zero_lt_one (hq v)).ne' (Nat.minFac_dvd _)
    show (1 : ℤ) ≤ (padicValNat ℓ (q v) : ℤ)
    exact_mod_cast this
  -- the level at `v` for the bound on the order at `v`
  refine ((hlev E r A hcen hrank hdiv hG' v (hΩ v hv) (ψ v)).2
    (orderAtZero (gam₁ v) + ∑ w ∈ Ω.erase v, e w * (orderAtZero (gam₁ w) - cl w))).elim
    fun U hU => ⟨U, hU.1, fun T hT hχT hσT => ?_⟩
  have hTm : IsOutsideComponentsMember hG' Ω s χ σ T := ⟨hT, hχT, hσT⟩
  choose gam hgam0 hgam using fun w => hex E r A hcen hrank hdiv hG' w (ψ w) T hT
  refine (hcmp E r A hcen hrank hdiv hG' Ω s χ H σ hσ ψ T T₁ gam gam₁ hTm hT₁
    (fun w _ => ⟨hgam0 w, hgam w⟩) (fun w _ => ⟨hgam₁0 w, hgam₁ w⟩)).elim fun c hc => ?_
  have hprod := prod_zpow_orderAtZero_sub_eq_one Ω q (fun w _ => hq w) gam gam₁
    (fun w _ => hgam0 w) (fun w _ => hgam₁0 w) c hc.1 hc.2
  have hsum := sum_zpow_padicValNat_eq_zero Ω q
    (fun w _ => (lt_trans zero_lt_one (hq w)).ne') _ ℓ hprod
  have hbound := le_add_sum_of_sum_mul_sub_eq_zero Ω hv e (fun w => orderAtZero (gam w))
    (fun w => orderAtZero (gam₁ w)) cl (fun w _ => Int.natCast_nonneg _) hev
    (fun w hw => hcl w hw T (gam w) hT (hgam0 w) (hgam w))
    (fun w hw => hcl w hw T₁ (gam₁ w) hT₁.1 (hgam₁0 w) (hgam₁ w)) hsum
  exact hU.2 T (gam v) hT (hgam0 v) (hgam v) hbound

/-- **The reduction of the uniform level on `Ω` to local gamma factors**, as a proposition: the
existence of local gamma factors (`DivisionMemberGammaExistsStatement`), the local conductor
bounds and fixed vectors (`DivisionMemberGammaLevelStatement`) and the comparison of the products
over `Ω` of the local gamma factors (`DivisionOutsideComponentsGammaComparisonStatement`) imply
`DivisionOutsideComponentsPlaceLevelStatement`. It is proved by
`divisionOutsideComponentsPlaceLevelReduction`. -/
def DivisionOutsideComponentsPlaceLevelReductionStatement : Prop :=
  DivisionMemberGammaExistsStatement → DivisionMemberGammaLevelStatement →
    DivisionOutsideComponentsGammaComparisonStatement →
      DivisionOutsideComponentsPlaceLevelStatement

/-- `DivisionOutsideComponentsPlaceLevelReductionStatement` holds, by
`divisionOutsideComponentsPlaceLevel_of_gamma`. -/
theorem divisionOutsideComponentsPlaceLevelReduction :
    DivisionOutsideComponentsPlaceLevelReductionStatement :=
  fun hex hlev hcmp => divisionOutsideComponentsPlaceLevel_of_gamma hex hlev hcmp

end Langlands.Automorphic.DivisionHeckeClass
