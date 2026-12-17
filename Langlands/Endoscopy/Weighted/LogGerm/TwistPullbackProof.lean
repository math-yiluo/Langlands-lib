import Langlands.Endoscopy.Weighted.LogGerm.TwistPullback
import Langlands.LocalField.CharZeroPadicRealization
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-! # Logarithmic expansions under twisted norm pullback -/

open Filter Topology Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I J : Type} [Fintype I] [Fintype J]
  {S : Finset (I → ℤ)} {S' : Finset (J → ℤ)} {D : J → I → ℤ}

private theorem unitPower_of_coprime [CharZero F] {m : ℕ} (hm : 0 < m)
    (hp : ¬ringChar (ResidueField F) ∣ m) : UnitPower F m := by
  let x := Units.mk0 (m : F) (Nat.cast_ne_zero.mpr hm.ne')
  refine ⟨hm, residueNormalizedAbsoluteValue_unit F x ?_⟩
  rw [Valuation.mem_unitGroup_iff]
  exact CharZeroLocalField.valuation_natCast_eq_one F hp

/-- The integral comparison gives one simultaneous choice of source roots and unit powers.
Injectivity on the real character spaces gives independence before removing the powers. -/
private theorem twist_rootPullback [CharZero F] (h : TwistRoots F S S' D) :
    ∃ b m, RootPullback S S' (torusMap (F := F) D) b m := by
  classical
  have aux : ∀ α, ∃ (b : I → ℤ) (m : ℕ), α ∈ S' → b ∈ S ∧ UnitPower F m ∧
      pullChar D α = m • b ∧ ∀ a : Torus F I, eval α (torusMap D a) = eval b a ^ m := by
    intro α
    by_cases hα : α ∈ S'
    · obtain ⟨b, hb, m, hm, hp, he⟩ := h.power α hα
      exact ⟨b, m, fun _ => ⟨hb, unitPower_of_coprime hm hp, he⟩⟩
    · exact ⟨0, 1, fun hmem => (hα hmem).elim⟩
  choose b m hbm using aux
  refine ⟨b, m, ?_, ?_⟩
  · intro α hα
    obtain ⟨hb, hm, _, he⟩ := hbm α hα
    exact ⟨hb, hm, he⟩
  · intro n α hα
    have he := fun k => hbm (α k) (hα.1 k)
    refine ⟨fun k => (he k).1, ?_⟩
    let w : Fin n → ℝˣ := fun k =>
      Units.mk0 (m (α k) : ℝ) (Nat.cast_ne_zero.mpr (he k).2.1.1.ne')
    apply (LinearIndependent.units_smul_iff _ w).mp
    have hi := hα.2.map' (pullReal D) (LinearMap.ker_eq_bot.mpr h.2.1)
    have heq : pullReal D ∘ (fun k j => (α k j : ℝ)) =
        w • (fun k i => ((b ∘ α) k i : ℝ)) := by
      funext k i
      change (∑ j, (D j i : ℝ) * (α k j : ℝ)) = (m (α k) : ℝ) * (b (α k) i : ℝ)
      have e := congrArg (Int.cast (R := ℝ)) (congrFun (he k).2.2.1 i)
      simpa [pullChar, Pi.smul_apply, nsmul_eq_mul] using e
    rwa [heq] at hi

private theorem sumRadius_spec : IsRadius (fun a : Torus F I =>
    ∑ i, residueNormalizedAbsoluteValue F ((a i : F) - 1)) := by
  refine ⟨fun a => Finset.sum_nonneg fun i _ => AbsoluteValue.nonneg _ _, ?_⟩
  have hi (i : I) : Tendsto (fun a : Torus F I => residueNormalizedAbsoluteValue F
      ((a i : F) - 1)) (𝓝 1) (𝓝 0) := by
    have hc : Continuous (fun a : Torus F I => fun _ : Unit => a i) :=
      continuous_pi fun _ => continuous_apply i
    have ht : Tendsto (fun a : Torus F I => fun _ : Unit => a i) (𝓝 1) (𝓝 1) :=
      hc.tendsto 1
    have h := (rankOneRadius_spec (F := F)).2.comp ht
    simpa only [Function.comp_def, rankOneRadius] using h
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hi i)

/-- The closed ball about one of radius less than one is a multiplicative subgroup.
Thus the same bound works for every integral character, including negative powers. -/
private theorem eval_dist_le {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (a : Torus F I)
    (ha : ∀ i, residueNormalizedAbsoluteValue F ((a i : F) - 1) ≤ r) (β : I → ℤ) :
    residueNormalizedAbsoluteValue F ((eval β a : F) - 1) ≤ r := by
  let v := residueNormalizedAbsoluteValue F
  have hv : IsNonarchimedean v := residueNormalizedAbsoluteValue_add_le_max F
  have hunit (x : F) (hx : v (x - 1) ≤ r) : v x = 1 := by
    have ht : v (x - 1) < v 1 := by rw [map_one]; exact hx.trans_lt hr'
    simpa only [sub_add_cancel, map_one] using hv.add_eq_right_of_lt v.map_neg ht
  let U : Subgroup Fˣ := {
    carrier := {x | v ((x : F) - 1) ≤ r}
    one_mem' := by simpa using hr
    mul_mem' := by
      intro x y hx hy
      change v ((x : F) * (y : F) - 1) ≤ r
      rw [show (x : F) * (y : F) - 1 = (x : F) * ((y : F) - 1) + ((x : F) - 1) by ring]
      apply (hv _ _).trans
      rw [map_mul, hunit x hx, one_mul]
      exact max_le hy hx
    inv_mem' := by
      intro x hx
      change v (((x⁻¹ : Fˣ) : F) - 1) ≤ r
      rw [show ((x⁻¹ : Fˣ) : F) - 1 = ((x⁻¹ : Fˣ) : F) * -((x : F) - 1) by
        rw [neg_sub, mul_sub, mul_one, Units.inv_mul], map_mul, v.map_neg,
        Units.val_inv_eq_inv_val, map_inv₀, hunit x hx, inv_one, one_mul]
      exact hx }
  exact U.prod_mem fun i _ => U.zpow_mem (ha i) (β i)

private theorem continuous_eval (β : I → ℤ) : Continuous (eval (F := F) β) := by
  unfold eval
  exact continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (β i)

/-- Compare distances to all the target root walls on a single neighborhood. -/
private theorem root_distances [CharZero F] {ξ : Torus F I →* Torus F J}
    {b : (J → ℤ) → I → ℤ} {m : (J → ℤ) → ℕ} (hr : RootPullback S S' ξ b m) :
    ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ α ∈ S',
      residueNormalizedAbsoluteValue F ((eval α (ξ a) : F) - 1) =
        residueNormalizedAbsoluteValue F ((eval (b α) a : F) - 1) := by
  apply (eventually_all_finite S'.finite_toSet).mpr
  intro α hα
  obtain ⟨_, hm, he⟩ := hr.1 α hα
  have ht : Tendsto (eval (F := F) (b α)) (𝓝 1) (𝓝 1) := by
    simpa [eval] using (continuous_eval (F := F) (b α)).tendsto 1
  filter_upwards [ht.eventually (unitPowerNorm F (m α) hm)] with a ha
  rw [he a, Units.val_pow_eq_pow_val]
  exact ha.2

/-- The matrix map preserves admissible domains up to a change of parameter and
sends points in general position near one to points in general position. -/
private theorem twist_controls [CharZero F] {b : (J → ℤ) → I → ℤ} {m : (J → ℤ) → ℕ}
    (hr : RootPullback S S' (torusMap (F := F) D) b m) :
    let ξ := torusMap (F := F) D
    let d := fun a : Torus F I => ∑ i, residueNormalizedAbsoluteValue F ((a i : F) - 1)
    let d' := fun a : Torus F J => ∑ j, residueNormalizedAbsoluteValue F ((a j : F) - 1)
    Controls S S' ξ d d' ∧
    ∀ᶠ a in 𝓝 1, (∀ α ∈ S, eval α a ≠ 1) → ∀ α ∈ S', eval α (ξ a) ≠ 1 := by
  intro ξ d d'
  have hd : IsRadius d := sumRadius_spec
  let K : ℝ := 1 + Fintype.card J
  have hK : 0 < K := add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg _)
  have hbound : ∀ᶠ a in 𝓝 1, d' (ξ a) ≤ K * d a := by
    filter_upwards [hd.2.eventually (gt_mem_nhds one_pos)] with a ha
    have hcoord (i : I) : residueNormalizedAbsoluteValue F ((a i : F) - 1) ≤ d a :=
      Finset.single_le_sum (f := fun k => residueNormalizedAbsoluteValue F ((a k : F) - 1))
        (fun k _ => AbsoluteValue.nonneg _ _) (Finset.mem_univ i)
    calc
      d' (ξ a) ≤ ∑ _j : J, d a :=
        Finset.sum_le_sum fun j _ => eval_dist_le (hd.1 a) ha a hcoord (D j)
      _ = (Fintype.card J : ℝ) * d a := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * d a := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hd.1 a)
  have hw := root_distances hr
  refine ⟨⟨⟨K, hK, hbound⟩, fun c hc => ⟨c / K, div_pos hc hK, ?_⟩⟩, ?_⟩
  · filter_upwards [hbound, hw] with a ha hroot hdom α hα
    rw [hroot α hα]
    apply lt_of_le_of_lt _ (hdom (b α) (hr.1 α hα).1)
    calc
      c / K * d' (ξ a) ≤ c / K * (K * d a) := mul_le_mul_of_nonneg_left ha (div_pos hc hK).le
      _ = c * d a := by rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
  · filter_upwards [hw] with a hroot hreg α hα he
    apply hreg (b α) (hr.1 α hα).1
    apply Units.ext
    apply (AbsoluteValue.map_sub_eq_zero_iff (residueNormalizedAbsoluteValue F) _ _).mp
    rw [Units.val_one, ← hroot α hα, he, Units.val_one, sub_self, map_zero]

/-- Pullback of expansions by the integral matrix and comparison of their constants
under uniqueness modulo errors and separation of constants on the source torus. -/
theorem twistPullback : TwistPullbackStatement.{u} := by
  intro F _ _ _ _ _ I J _ _ S S' D h ξ d d'
  have hc : Continuous ξ := continuous_pi fun j => continuous_eval (D j)
  obtain ⟨b, m, hr⟩ := twist_rootPullback h
  have hd : IsRadius d := sumRadius_spec
  have hd' : IsRadius d' := sumRadius_spec
  obtain ⟨hcontrol, hgen⟩ := twist_controls hr
  refine ⟨hc, ⟨b, m, hr⟩, hd, hd', hcontrol, hgen, ?_⟩
  obtain ⟨_, hp, he, hx⟩ := logGermTransfer.{u}
  intro f c hf
  have hpull : Expansion S d (f ∘ ξ) c := by
    obtain ⟨v, hv, r, hrpos, herr⟩ := hf
    have hct := (hp F I J S S' ξ b m hc hr).2.2 v c hv
    exact ⟨v ∘ ξ, hct, r, hrpos, he F I J S S' ξ d d' hc hd hd' hcontrol r hrpos (f - v) herr⟩
  refine ⟨hpull, ?_⟩
  intro g e hg heq hu hs
  exact hx F I S d hd hu hs (f ∘ ξ) g c e hpull hg heq

end Langlands.Endoscopy.Weighted.LogGerm
