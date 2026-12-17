import Langlands.Endoscopy.Real.ArthurFinitePlace

/-! # Counting distinct characters of square one at an auxiliary place -/

set_option autoImplicit false

namespace Langlands.Endoscopy.Real

open HarmonicAnalysis ArthurPlace ValuativeRel

universe u

/-- Evaluation on a lift of a generator of the nonzero value group distinguishes
unramified quasicharacters. Either choice of generator works. -/
private theorem exists_unramified_eval (K : Type u) [Field K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] :
    ∃ π : Kˣ, ∀ χ ψ : Quasicharacter K,
      ¬ Ramified χ → ¬ Ramified ψ → χ π = ψ π → χ = ψ := by
  let v := Units.map (valuation K).toMonoidHom
  obtain ⟨g, hg⟩ := exists_zpow_surjective (ValueGroupWithZero K)ˣ
  obtain ⟨a, ha⟩ := valuation_surjective (g : ValueGroupWithZero K)
  have ha₀ : a ≠ 0 := by
    intro h
    exact g.ne_zero (ha.symm.trans (by rw [h, map_zero]))
  let π := Units.mk0 a ha₀
  have hπ : v π = g := Units.ext ha
  refine ⟨π, fun χ ψ hχ hψ heq => DFunLike.ext _ _ fun x => ?_⟩
  obtain ⟨n, hn⟩ := hg (v x)
  change g ^ n = v x at hn
  have hx : valuation K ((x / π ^ n : Kˣ) : K) = 1 := by
    change (v (x / π ^ n) : ValueGroupWithZero K) = 1
    rw [map_div, map_zpow, hπ, hn, div_self']
    rfl
  have hu (η : Quasicharacter K) (hη : ¬ Ramified η) : η x = η π ^ n := by
    have h : η (x / π ^ n) = 1 := by
      by_contra hne
      exact hη ⟨_, hx, hne⟩
    rwa [map_div, map_zpow, div_eq_one] at h
  rw [hu χ hχ, hu ψ hψ, heq]

/-- In a sparse multiset there is room for at most one ramified character
in addition to the two possible unramified characters of square one. -/
theorem arthurCharacterBound : ArthurCharacterBoundStatement.{u} := by
  classical
  intro K _ _ _ _ _ N s χ hs hmem hinj hsq
  let r (i : Fin N) := Ramified (χ i)
  have hr : (Finset.univ.filter r).card ≤ 1 := by
    calc
      _ ≤ (s.filter Ramified).toFinset.card := by
        refine Finset.card_le_card_of_injOn χ ?_ hinj.injOn
        intro i hi
        exact Multiset.mem_toFinset.mpr
          (Multiset.mem_filter.mpr ⟨hmem i, (Finset.mem_filter.mp hi).2⟩)
      _ ≤ _ := (Multiset.toFinset_card_le _).trans hs
  obtain ⟨π, hπ⟩ := exists_unramified_eval K
  have hu : (Finset.univ.filter fun i => ¬ r i).card ≤ 2 := by
    calc
      _ ≤ ({1, -1} : Finset ℂ).card := by
        refine Finset.card_le_card_of_injOn (fun i => (χ i π : ℂ)) ?_ ?_
        · intro i _
          have h : (χ i π : ℂ) ^ 2 = 1 := by
            rw [← Units.val_pow_eq_pow_val, hsq]
            rfl
          exact Finset.mem_insert.mpr ((sq_eq_one_iff.mp h).imp_right Finset.mem_singleton.mpr)
        · intro i hi j hj heq
          exact hinj (hπ _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
            (Units.ext heq))
      _ ≤ _ := by norm_num
  have h := Nat.add_le_add hr hu
  rwa [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin] at h

end Langlands.Endoscopy.Real
