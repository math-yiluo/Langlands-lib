import Langlands.Geometry.Building.PositiveDepth.SplitTorusStatement
import Langlands.Geometry.Building.PositiveDepth.SplitTorusCoordinates
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerTorus
import Langlands.Geometry.Building.KPWeaklyInducedTorus
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-!
# Positive-depth quotients of a split torus: proof

This module proves `SplitTorusPositiveDepthStatement` (`splitTorusPositiveDepth`). For the split
torus `T = 𝔾ₘ^I` over a nonarchimedean local field `F` and `P = ParahoricBuildingData.ofTorus T _`,
`P_{x,r}` is the minimal congruent subgroup `T(F)_r` at every point `x` and every depth `r ≥ 0`
(`positiveDepthGroup_splitTorus`). For `r > 0`, `T(F)_r = (1 + 𝔪^⌈r⌉)^I` in the coordinates
`T(F) ≃ (Fˣ)^I` (`minimalCongruentBasePoints_splitTorus_eq_comap`). Further,
`P_{x,r+} = P_{x,⌊r⌋+1}` (`positiveDepthGroupPlus_splitTorus`), and the scalar extension of `T` to
`K = F^ur` is weakly induced with `L = K` (`hasWeaklyInducedMaximallySplitTorus_splitTorus`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj NNReal ValuativeRel

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- `K = F^ur`, as an intermediate field of `F^sep/K`, is tamely ramified over itself: every
value of `F^ur` is a value of `F`. -/
theorem isTamelyRamifiedOverUnramifiedClosure_bot :
    IsTamelyRamifiedOverUnramifiedClosure F ⊥ := by
  refine ⟨1, one_pos, ?_, fun x _ => ?_⟩
  · rw [Nat.dvd_one]
    exact CharP.ringChar_ne_one
  · obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp x.2
    obtain ⟨a, ha⟩ := LocalGalois.Separable.fixedFieldValuesFromBase F y
    refine ⟨a, ?_⟩
    rw [pow_one, intermediateValuation_apply, ← hy]
    have hb := LocalGalois.Separable.fixedFieldValuation_base F a
    change LocalGalois.Separable.fixedFieldValuation F y = _
    rw [ha, ← hb]
    rfl

/-- A split torus over `K = F^ur` is weakly induced (KP Definition B.6.2), with `L = K`. -/
theorem isWeaklyInducedTorus_of_isSplitTorus
    (S : CommGroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    (hS : IsSplitTorus S.toGrp) : IsWeaklyInducedTorus F S :=
  ⟨⊥, inferInstance, isTamelyRamifiedOverUnramifiedClosure_bot F,
    GeneralLinearParahoric.isInducedTorus_of_isSplitTorus _ (hS.baseChange _)⟩

variable (I : Type u) [Finite I]

local notation "T" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I

local instance : IsAffineHom (T).toGrp.X.hom := isAffineHom_splitTorus_spec _ I

local notation "P" =>
  ParahoricBuildingData.ofTorus T (IsSplitTorus.isTorus (isSplitTorus_splitTorus I))

/-- For `T = 𝔾ₘ^I`, `P_{x,r} = T(F)_r` at every point `x`: there are no relative roots, and
the centralizer of the maximal split torus is `T` itself. -/
theorem positiveDepthGroup_splitTorus (hS : IsTorus (torusUnramifiedBaseChange F T).toGrp)
    (x : (P).Apartment) (r : ℝ≥0) :
    (P).positiveDepthGroup x r = minimalCongruentBasePoints F T hS r := by
  have hZ : IsTorus (P).centralizer.Z := IsSplitTorus.isTorus (isSplitTorus_splitTorus I)
  have : Smooth (T).toGrp.X.hom := (P).isConnectedReductive.smooth
  have hΦ := ValuationBuildingData.relativeRoots_eq_empty_of_commutative (P).i
    (P).isMaximalSplitTorus.isSplitSubtorus
  have : IsEmpty (relativeRoots (P).i) := Set.isEmpty_coe_sort.2 hΦ
  have hsharp : (P).apartment.sharpFiltration x (fun _ => (r : ℝ)) = ⊥ := iSup_of_empty _
  have hid : rationalPoints.map (𝟙 (T).toGrp) = MonoidHom.id _ := by
    ext z : 1
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, MonoidHom.id_apply]
  change ((P).minimalCongruentCentralizerPoints r).map (rationalPoints.map (𝟙 (T).toGrp)) ⊔
    (P).apartment.sharpFiltration x (fun _ => (r : ℝ)) = _
  rw [hsharp, sup_bot_eq, hid, Subgroup.map_id,
    (P).minimalCongruentCentralizerPoints_eq_basePoints hZ r]
  rfl

private theorem lt_natCast_floor_add_one (r : ℝ≥0) :
    r < ((⌊(r : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

private theorem ceil_coe_natCast (n : ℕ) : ⌈((n : ℝ≥0) : ℝ)⌉₊ = n := by
  rw [NNReal.coe_natCast, Nat.ceil_natCast]

/-- **`[P_{x,r} : P_{x,s}] = q^((⌈s⌉ - ⌈r⌉)·|I|)`** for `T = 𝔾ₘ^I` and `0 < r ≤ s`. -/
theorem card_positiveDepthQuotient_splitTorus (x : (P).Apartment) {r s : ℝ≥0} (hr : 0 < r)
    (hrs : r ≤ s) :
    Nat.card ((P).positiveDepthGroup x r ⧸
        ((P).positiveDepthGroup x s).subgroupOf ((P).positiveDepthGroup x r)) =
      Nat.card 𝓀[F] ^ ((⌈(s : ℝ)⌉₊ - ⌈(r : ℝ)⌉₊) * Nat.card I) := by
  have hS : IsTorus (torusUnramifiedBaseChange F T).toGrp :=
    IsTorus.baseChange (IsSplitTorus.isTorus (isSplitTorus_splitTorus I))
  change ((P).positiveDepthGroup x s).relIndex ((P).positiveDepthGroup x r) = _
  rw [positiveDepthGroup_splitTorus F I hS, positiveDepthGroup_splitTorus F I hS]
  exact relIndex_minimalCongruentBasePoints_splitTorus F I hS hr hrs

/-- For `T = 𝔾ₘ^I`, `P_{x,r+} = P_{x,⌊r⌋+1}`: the groups `P_{x,s}` only depend on `⌈s⌉`. -/
theorem positiveDepthGroupPlus_splitTorus (x : (P).Apartment) (r : ℝ≥0) :
    (P).positiveDepthGroupPlus x r =
      (P).positiveDepthGroup x ((⌊(r : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) := by
  have hS : IsTorus (torusUnramifiedBaseChange F T).toGrp :=
    IsTorus.baseChange (IsSplitTorus.isTorus (isSplitTorus_splitTorus I))
  have hs₀ := lt_natCast_floor_add_one r
  have hs₀pos : 0 < ((⌊(r : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) := lt_of_le_of_lt r.2 hs₀
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    have hs0 : 0 < s := lt_of_le_of_lt r.2 hs
    change (P).positiveDepthGroup x s ≤ _
    rw [positiveDepthGroup_splitTorus F I hS, positiveDepthGroup_splitTorus F I hS,
      minimalCongruentBasePoints_splitTorus_eq_comap F I hS hs0,
      minimalCongruentBasePoints_splitTorus_eq_comap F I hS hs₀pos, ceil_coe_natCast]
    have hlt : ⌊(r : ℝ)⌋₊ < ⌈(s : ℝ)⌉₊ := by
      have h : (⌊(r : ℝ)⌋₊ : ℝ) < (⌈(s : ℝ)⌉₊ : ℝ) :=
        lt_of_le_of_lt (Nat.floor_le r.2) (lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hs)
          (Nat.le_ceil _))
      exact_mod_cast h
    intro t ht
    simp only [Subgroup.mem_comap, Subgroup.mem_pi] at ht ⊢
    exact fun i hi => FML.unitFiltration_le_of_le F (Nat.succ_pos _) hlt (ht i hi)
  · exact le_iSup₂_of_le (f := fun s (_ : r < s) => (P).positiveDepthGroup x s) _ hs₀ le_rfl

/-- `[P_{x,r} : P_{x,r+}] = q^((⌊r⌋ + 1 - ⌈r⌉)·|I|)` for `T = 𝔾ₘ^I` and `r > 0`. -/
theorem card_positiveDepthGraded_splitTorus (x : (P).Apartment) {r : ℝ≥0} (hr : 0 < r) :
    Nat.card ((P).positiveDepthGroup x r ⧸
        ((P).positiveDepthGroupPlus x r).subgroupOf ((P).positiveDepthGroup x r)) =
      Nat.card 𝓀[F] ^ ((⌊(r : ℝ)⌋₊ + 1 - ⌈(r : ℝ)⌉₊) * Nat.card I) := by
  rw [positiveDepthGroupPlus_splitTorus F I x r,
    card_positiveDepthQuotient_splitTorus F I x hr (lt_natCast_floor_add_one r).le,
    ceil_coe_natCast]

/-- The torus clause of condition (1) of KP §13.5 holds for `𝔾ₘ^I`: its scalar extension to
`K = F^ur` is a split, hence weakly induced, maximally split maximal torus of itself. -/
theorem hasWeaklyInducedMaximallySplitTorus_splitTorus :
    HasWeaklyInducedMaximallySplitTorus F (T).toGrp := by
  have hZ : IsTorus (P).centralizer.Z := IsSplitTorus.isTorus (isSplitTorus_splitTorus I)
  exact ⟨_, _, (P).isMaximallySplitMaximalTorus_centralizer_baseChange hZ,
    isWeaklyInducedTorus_of_isSplitTorus F _ ((isSplitTorus_splitTorus I).baseChange _)⟩

/-- **Positive-depth quotients of `𝔾ₘ^I`.** All clauses of `SplitTorusPositiveDepthStatement`. -/
theorem splitTorusPositiveDepth : SplitTorusPositiveDepthStatement.{u} := by
  intro F _ _ _ _ I _ G Q q d x
  have h1 : ∀ r s : ℝ≥0, 0 < r → r ≤ s →
      Nat.card (Q.positiveDepthGroup x r ⧸
          (Q.positiveDepthGroup x s).subgroupOf (Q.positiveDepthGroup x r)) =
        q ^ ((⌈(s : ℝ)⌉₊ - ⌈(r : ℝ)⌉₊) * d) :=
    fun r s hr hrs => card_positiveDepthQuotient_splitTorus F I x hr hrs
  have hc32 : ⌈((3 / 2 : ℝ≥0) : ℝ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hc2 : ⌈((2 : ℝ≥0) : ℝ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hc3 : ⌈((3 : ℝ≥0) : ℝ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hc4 : ⌈((4 : ℝ≥0) : ℝ)⌉₊ = 4 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨h1, fun n hn => ?_, fun r hr hnat => ?_, hasWeaklyInducedMaximallySplitTorus_splitTorus F I,
    ⟨by norm_num, ?_, by norm_num, ?_⟩, ⟨by norm_num, ?_, ?_⟩⟩
  · rw [card_positiveDepthGraded_splitTorus F I x (by exact_mod_cast hn), NNReal.coe_natCast,
      Nat.floor_natCast, Nat.ceil_natCast, Nat.add_sub_cancel_left, one_mul]
  · rw [card_positiveDepthGraded_splitTorus F I x hr]
    have hlt : ⌊(r : ℝ)⌋₊ < ⌈(r : ℝ)⌉₊ := by
      by_contra hle
      refine hnat ⟨⌊(r : ℝ)⌋₊, le_antisymm (Nat.floor_le r.2) ?_⟩
      exact (Nat.le_ceil _).trans (by exact_mod_cast not_lt.mp hle)
    have hle := Nat.ceil_le_floor_add_one (r : ℝ)
    rw [show ⌊(r : ℝ)⌋₊ + 1 - ⌈(r : ℝ)⌉₊ = 0 by omega, zero_mul, pow_zero]
  · rintro ⟨r₀, n, hr₀, hn, h, h'⟩
    have hr₀' : (r₀ : ℝ) < 1 := by exact_mod_cast hr₀
    have h₀ : (0 : ℝ) ≤ r₀ := r₀.2
    have hR : (3 / 2 : ℝ) = r₀ + n := by
      have := congrArg ((↑) : ℝ≥0 → ℝ) h
      push_cast at this
      exact this
    have hR' : (3 : ℝ) ≤ r₀ + 2 * n := by
      have := NNReal.coe_le_coe.mpr h'
      push_cast at this
      exact this
    have hn1 : 1 < n := by
      have : (1 : ℝ) < n := by linarith
      exact_mod_cast this
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  · rw [h1 _ _ (by norm_num) (by norm_num), hc3, hc32, show 3 - 2 = 1 from rfl, one_mul]
  · exact ⟨0, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [h1 _ _ (by norm_num) (by norm_num), hc4, hc2]

end Langlands.Geometry.Building
