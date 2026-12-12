import Langlands.Covering.KazhdanPatterson.KPTemperedUnitLift

/-! # Splitting one block using an eigenvalue on its first child -/

noncomputable section

namespace Langlands.KazhdanPatterson.TemperedSummand

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open MeasureTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {r : ℕ} (B : BlockShape r) (S : BlockRefinement B) (i : Fin B.length)
  (h₂ : (S i).length = 2) (h₁ : ∀ j, j ≠ i → (S j).length = 1)

set_option quotPrecheck false
local notation "C" => B.flatten S
local notation "p" => B.flattenOuter S
local notation "k₀" => B.flattenBlockEquiv S ⟨i, ⟨0, by rw [h₂]; decide⟩⟩

include h₂ h₁ in
theorem length_lt_flatten_of_split : B.length < (C).length := by
  have he : (C).length = ∑ j : Fin B.length, (S j).length := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using
      (Fintype.card_congr (B.flattenBlockEquiv S)).symm
  rw [he]
  calc
    B.length = ∑ _ : Fin B.length, (1 : ℕ) := by simp
    _ < _ := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · subst j; omega
        · exact (h₁ j hj).ge
      · exact ⟨i, Finset.mem_univ _, by omega⟩

include h₂ in
private theorem prefix_iff (k : Fin (C).length) : k ≤ k₀ ↔ (p) k < i ∨ k = k₀ := by
  rw [le_iff_lt_or_eq]
  obtain ⟨⟨j,l⟩, rfl⟩ := (B.flattenBlockEquiv S).surjective k
  simp only [B.flattenBlockEquiv_lt_iff, B.flattenOuter_flattenBlockEquiv,
    Nat.not_lt_zero, and_false, or_false]

include h₂ h₁ in
private theorem same_outer_iff (k l : Fin (C).length) (hk : k ≠ k₀) :
    (p) l = (p) k ↔ l = k ∨ ((p) k = i ∧ l = k₀) := by
  constructor
  · obtain ⟨⟨j,x⟩, rfl⟩ := (B.flattenBlockEquiv S).surjective k
    obtain ⟨⟨a,y⟩, rfl⟩ := (B.flattenBlockEquiv S).surjective l
    simp only [B.flattenOuter_flattenBlockEquiv]
    intro h
    subst a
    by_cases hj : j = i
    · subst j
      have hx : x.val ≠ 0 := by
        intro h0
        apply hk
        rw [show x = ⟨0, by omega⟩ from Fin.ext h0]
      by_cases hy : y = x
      · left; rw [hy]
      · right
        refine ⟨rfl, ?_⟩
        rw [show y = ⟨0, by omega⟩ from Fin.ext (by change y.val = 0; omega)]
    · have hlen := h₁ j hj
      left
      rw [show y = x from Fin.ext (by omega)]
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · rw [h', B.flattenOuter_flattenBlockEquiv, h]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (X : KPGenuineSmoothRep.{0, 0} σ D.topology ε)
  (τ : KPGenuineLeviSmoothRep.{0, 0} σ D.topology ε B)

local notation "u₀" => (LocalFieldData.ofInstances F).uniformizerUnit ^ n
local notation "Y" => (refinedCoveredFineJacquetFunctor B S σ D hn).obj τ.obj

include h₂ h₁ in
private theorem recover_blocks
    (W : letI := D.topology; SmoothRep.{0, 0, 0} ℂ (leviPreimage C σ))
    (hu : letI := D.topology; UnitBlocks σ B τ.obj.representation)
    (hq : letI := D.topology; W.IsQuotient Y)
    (hf : letI := D.topology; UnitLift σ C W.representation (fun l => if l = k₀ then u₀ else 1)) :
    letI := D.topology
    UnitBlocks σ C W.representation := by
  let := D.topology
  apply (unitBlocks_iff σ C W.representation).mpr
  intro k
  by_cases hk : k = k₀
  · rw [hk]; exact hf
  have hw := (unitLift_refined σ B S D hn τ.obj _ ((unitBlocks_iff σ B _).mp hu ((p) k))).quotient hq
  by_cases hki : (p) k = i
  · convert hw.mul hf.inv using 1
    funext l
    simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply]
    simp only [same_outer_iff B S i h₂ h₁ k l hk]
    simp only [hki, true_and]
    by_cases hl : l = k₀
    · simp [hl, Ne.symm hk]
    · simp [hl]
  · convert hw using 1
    funext l
    simp only [Function.comp_apply, same_outer_iff B S i h₂ h₁ k l hk, hki, false_and, or_false]

set_option maxHeartbeats 1800000 in
include h₂ h₁ in
/-- An eigenvalue of norm at least one on the first new block allows the split. -/
theorem hasUnitQuotient_of_split (hr : 0 < r) (hi : letI := D.topology; X.obj.IsIrreducible)
    (ht : letI := D.topology
      let Q := σ.Extension ⧸ Subgroup.center σ.Extension
      letI : MeasurableSpace Q := borel Q
      ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsTemperedModCenter X.obj.representation μ)
    (hq : letI := D.topology; τ.obj.IsQuotient ((kpNormalizedJacquet σ D hn ε B).obj X).obj)
    (hu : letI := D.topology; UnitBlocks σ B τ.obj.representation)
    (x : Subgroup.center (leviPreimage C σ))
    (hx : projection σ x.val.val = (C).blockScalar F (fun l => if l = k₀ then u₀ else 1))
    (t : ℂ) (ht₁ : 1 ≤ ‖t‖)
    (hv : letI := D.topology; Module.End.HasEigenvalue ((Y).representation x.val) t) :
    HasUnitQuotient σ D hn ε X C := by
  let := D.topology
  let a : Fin (C).length → Fˣ := fun l => if l = k₀ then u₀ else 1
  let b : Fin (C).length → Fˣ := (fun j => if j ∈ Finset.Iio i then u₀ else 1) ∘ (p)
  have hb : UnitLift σ C (Y).representation b := unitLift_refined σ B S D hn τ.obj _
    (UnitBlocks.subset σ B τ.obj.representation hu (Finset.Iio i))
  obtain ⟨y, hy, s, hs, hsy⟩ := hb
  have he (l : Fin (C).length) : (b * a) l = if l ≤ k₀ then u₀ else 1 := by
    simp only [b, a, Pi.mul_apply, Function.comp_apply, Finset.mem_Iio, prefix_iff B S i h₂]
    by_cases hl : l = k₀
    · simp [hl]
    · simp [hl]
  have hmono : Monotone (fun l => ValuativeRel.valuation F ((b * a) l : F)) := by
    intro j k hjk
    dsimp only
    rw [he, he]
    split_ifs with hj hk hk
    · exact le_rfl
    · rw [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one]
      exact pow_le_one₀ zero_le (kpTempered_uniformizer_lt (F := F)).le
    · exact (hj (hjk.trans hk)).elim
    · exact le_rfl
  have hz : projection σ (y * x).val.val = (C).blockScalar F (b * a) := by
    change projection σ (y.val.val * x.val.val) = _
    rw [map_mul, hy, hx, map_mul]
  refine unitQuotient_of_weakEigenvalue σ D hn ε X hr hi ht C Y (quotient_refined σ D hn ε X B S τ hq)
    (y * x) (b * a) hz hmono (s * t) (by rwa [norm_mul, hs, one_mul]) ?_ ?_
  · obtain ⟨v, h⟩ := hv.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, h.2⟩
    change (Y).representation (y.val * x.val) v = _
    rw [map_mul, Module.End.mul_apply, h.apply_eq_smul, hsy, mul_smul]
  · intro W hw hunit
    have hb' : UnitLift σ C W.representation b :=
      ⟨y, hy, s, hs, acts_of_quotient hw y.val s hsy⟩
    have hz' : UnitLift σ C W.representation (b * a) := ⟨y * x, hz, hunit⟩
    have ha := hb'.inv.mul hz'
    rw [inv_mul_cancel_left] at ha
    exact recover_blocks B S i h₂ h₁ σ D hn ε τ W hu hw ha

end Langlands.KazhdanPatterson.TemperedSummand
