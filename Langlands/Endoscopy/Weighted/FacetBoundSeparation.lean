import Langlands.Endoscopy.Weighted.FacetBoundBracket
import Langlands.Endoscopy.Weighted.FacetRootSlopes
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Separating the root coordinates in a Lie filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SubsystemMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {U R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {W : Words U} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
attribute [local instance] rootsFinite

theorem inv_unit {c : K} (h : ν c = 0) : ν c⁻¹ = 0 := by
  have hc := FixesRational.ne_zero_of_addValuation_eq_zero h
  have e := congrArg ν (inv_mul_cancel₀ hc)
  rwa [AddValuation.map_mul, h, add_zero, AddValuation.map_one] at e

private theorem small_difference (A : FieldFrame k F) (hp : 5 ≤ ringChar k)
    {n : ℤ} (h : -1 ≤ n ∧ n ≤ 1) : ν (((2 - n : ℤ)) : K) = 0 := by
  apply ord_int A
  have hu := natCast_ne_zero_of_lt_five hp (n := (2 - n).toNat) (by omega) (by omega)
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ 2 - n)] at hu

/-- One of the two coroots distinguishes the given roots by a unit. -/
theorem separating_coroot (A : FieldFrame k F) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {a b : R} (hab : a ≠ b) :
    ∃ j : R, ν (toralCoroot K j (D.datum.root a) - toralCoroot K j (D.datum.root b)) = 0 := by
  have hn : (a : D.I) ≠ b := fun e => hab (Subtype.ext e)
  by_cases h : D.datum.root a = -D.datum.root b
  · refine ⟨b, ?_⟩
    have h2 : ν (2 : K) = 0 := by
      simpa using ord_int A (n := 2) (by simpa using two_ne_zero_bar hp hr a)
    rw [h, map_neg, toralCoroot_apply, RootPairing.root_coroot_two, Int.cast_ofNat,
      show -(2 : K) - 2 = -(2 * 2) by ring, AddValuation.map_neg, AddValuation.map_mul,
      h2, zero_add]
  have h2 : 2 ≤ Module.finrank ℤ D.X := by
    simpa using (RootPairing.IsReduced.linearIndependent D.datum hn h).fintype_card_le_finrank
  have hp5 : 5 ≤ ringChar k := by
    have := hp.2.1
    have hprime := hp.1
    by_contra hlt
    rw [show ringChar k = 4 by omega] at hprime
    exact absurd hprime (by norm_num)
  have hm := D.datum.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' a b
    (D.datum.root.injective.ne hn) h
  have he (i j : D.I) : D.datum.pairingIn ℤ i j = D.datum.pairing i j := by
    simpa using D.datum.algebraMap_pairingIn ℤ i j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, he] at hm
  have hsmall : (-1 ≤ D.datum.pairing a b ∧ D.datum.pairing a b ≤ 1) ∨
      (-1 ≤ D.datum.pairing b a ∧ D.datum.pairing b a ≤ 1) := by omega
  rcases hsmall with hsmall | hsmall
  · refine ⟨b, ?_⟩
    rw [← AddValuation.map_neg, neg_sub, toralCoroot_apply, toralCoroot_apply,
      RootPairing.root_coroot_two, RootPairing.root_coroot_eq_pairing, ← Int.cast_sub]
    exact small_difference A hp5 hsmall
  · refine ⟨a, ?_⟩
    rw [toralCoroot_apply, toralCoroot_apply, RootPairing.root_coroot_two,
      RootPairing.root_coroot_eq_pairing, ← Int.cast_sub]
    exact small_difference A hp5 hsmall

/-- The properties of the transported bounds used for separation and for
the inequalities on the depths of the root lines. -/
structure Compatible (C : Chart R P)
    (H : ℚ → Additive (lieKernel C.G K) → Prop) : Prop where
  add {d X Y} : H d X → H d Y → H d (X + Y)
  scale {d X} (c : K) : 0 ≤ ν c → H d X → H d (c • X)
  bracket {d e X Y} : H d X → H e Y → H (d + e) ⁅X, Y⁆
  toral (d : ℚ) (T : ToralPoint D K) : H d (C.expand (T, 0)) ↔
    ∀ χ, ((d : ℝ) : WithTop ℝ) ≤ ν (T χ)

namespace Compatible

private abbrev Space (C : Chart R P) := Additive (lieKernel C.G K)

variable {H : ℚ → Space C → Prop} (h : Compatible C H)
  {d : ℚ} {X Y : Space C}

include h

theorem sub (hx : H d X) (hy : H d Y) : H d (X - Y) := by
  rw [sub_eq_add_neg, ← neg_one_smul K]
  exact h.add hx (h.scale _ (by simp [AddValuation.map_neg]) hy)

theorem unscale {c : K} (hc : ν c = 0) (hx : H d (c • X)) : H d X := by
  have hx' := h.scale _ (inv_unit hc).ge hx
  rwa [inv_smul_smul₀ (FixesRational.ne_zero_of_addValuation_eq_zero hc)] at hx'

theorem coroot (j : R) : H 0 (C.expand (toralCoroot K j, 0)) := by
  apply (h.toral _ _).mpr
  intro χ
  rw [toralCoroot_apply, Rat.cast_zero, WithTop.coe_zero]
  exact zero_le_addValuation_intCast _ _

theorem act (j : R) (hx : H d X) : H d ⁅C.expand (toralCoroot K j, 0), X⁆ := by
  simpa only [zero_add] using h.bracket (h.coroot j) hx

private theorem erase_coordinates (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (a : R) (z : R → K)
    (hz : H d (∑ i, z i • C.root i)) (s : Finset R) (ha : a ∉ s) :
    ∃ y : R → K, H d (∑ i, y i • C.root i) ∧ y a = z a ∧ ∀ b ∈ s, y b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z, hz, rfl, by simp⟩
  | insert b s hb ih =>
    rw [Finset.mem_insert, not_or] at ha
    obtain ⟨y, hy, hya, hys⟩ := ih ha.2
    obtain ⟨j, hj⟩ := separating_coroot A hp hr ha.1
    let t (i : R) := toralCoroot K j (D.datum.root i)
    let δ := t a - t b
    have hd : ν δ = 0 := hj
    have ht : 0 ≤ ν (t b) := by
      unfold t
      rw [toralCoroot_apply]
      exact zero_le_addValuation_intCast _ _
    refine ⟨fun i => δ⁻¹ * (t i - t b) * y i, ?_, ?_, ?_⟩
    · have he := h.scale _ (inv_unit hd).ge (h.sub (h.act j hy) (h.scale (t b) ht hy))
      rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum] at he
      convert he using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lie_smul, toral_root, smul_smul, smul_smul, ← sub_smul, smul_smul]
      congr 1
      unfold t
      ring
    · dsimp only
      rw [show t a - t b = δ from rfl,
        inv_mul_cancel₀ (FixesRational.ne_zero_of_addValuation_eq_zero hd), one_mul, hya]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · simp only [hys i hi, mul_zero]

theorem root_projection (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hx : H d X) (a : R) :
    H d ((C.expand.symm X).2 a • C.root a) := by
  classical
  let z (i : R) := (C.expand.symm X).2 i * toralCoroot K a (D.datum.root i)
  have hz : H d (∑ i, z i • C.root i) := by
    have he := h.act a hx
    rw [decompose C X, lie_add, toral_toral, zero_add, lie_sum] at he
    simpa only [z, lie_smul, toral_root, smul_smul] using he
  obtain ⟨y, hy, hya, hys⟩ := h.erase_coordinates hp hr a z hz (Finset.univ.erase a)
    (Finset.notMem_erase _ _)
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    (fun b hb hba => by rw [hys b (Finset.mem_erase.mpr ⟨hba, hb⟩), zero_smul]), hya] at hy
  unfold z at hy
  rw [toralCoroot_apply, RootPairing.root_coroot_two, mul_comm, ← smul_smul] at hy
  exact h.unscale (ord_int A (n := 2) (by simpa using two_ne_zero_bar hp hr a)) hy

theorem root_sum (z : R → K) (hz : ∀ a, H d (z a • C.root a)) :
    H d (∑ a, z a • C.root a) := by
  classical
  suffices ∀ s : Finset R, H d (∑ a ∈ s, z a • C.root a) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he := (h.toral d 0).mpr (by simp)
    change H d (C.expand 0) at he
    simpa using he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact h.add (hz a) ih

theorem rootBound_iff (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (q : R → ℚ)
    (hq : ∀ (a : R) (d : ℚ) (z : K), H d (z • C.root a) ↔
      (((d - q a : ℚ) : ℝ) : WithTop ℝ) ≤ ν z) :
    rootBound C q d X ↔ H d X := by
  constructor
  · rintro ⟨ht, hr'⟩
    rw [decompose C X]
    exact h.add ((h.toral d _).mpr ht) (h.root_sum _ fun a => (hq a d _).mpr (hr' a))
  · intro hx
    have ha := h.root_projection hp hr hx
    refine ⟨(h.toral d _).mp ?_, fun a => (hq a d _).mp (ha a)⟩
    have he := h.sub hx (h.root_sum (C.expand.symm X).2 ha)
    nth_rw 1 [decompose C X] at he
    rwa [add_sub_cancel_right] at he

variable {q : R → ℚ}
  (hq : ∀ (a : R) (d : ℚ), H d (C.root a) ↔ d ≤ q a)
  (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy W)

include hq hp hr hC

theorem depth_opposite (a b : R) (hb : D.datum.root b = -D.datum.root a) :
    q a + q b ≤ 0 := by
  have he := h.bracket ((hq a _).mpr le_rfl) ((hq b _).mpr le_rfl)
  obtain ⟨z, hz, he'⟩ := unit_opposite hp hr hC hb
  rw [he'] at he
  apply depth_coroot_le_zero (C := C) (v := 0) (a := a) hp hr
  unfold Chart.splitBound
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨(h.toral _ _).mp (h.unscale hz he), by simp⟩

theorem depth_sum (a b c : R) (hc : D.datum.root c = D.datum.root a + D.datum.root b) :
    q a + q b ≤ q c := by
  have he := h.bracket ((hq a _).mpr le_rfl) ((hq b _).mpr le_rfl)
  obtain ⟨z, hz, he'⟩ := unit_triple hp hr hC hc
  rw [he'] at he
  exact (hq c _).mp (h.unscale hz he)

end Compatible

end Langlands.Endoscopy.Weighted.Facet.SubsystemMotion
