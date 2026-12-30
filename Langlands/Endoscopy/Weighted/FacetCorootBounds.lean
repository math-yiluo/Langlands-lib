import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof
import Langlands.Endoscopy.Weighted.FacetSplitRealizationProof
import Langlands.Endoscopy.Weighted.FacetSplitCocharacterWeights
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Geometric weight components and integral coroot tests -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie RationalLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

attribute [local instance] rootsFinite affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} (C : Chart R P)
  {N : ℕ} {W : Words I} {v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "V" => Additive (lieKernel C.G (SeparableClosure F))

/-- The zero weight labels the entire Cartan subalgebra. -/
def wt : Option R → D.X
  | none => 0
  | some a => D.datum.root a

/-- Projection to the Cartan subalgebra or to a single root line. -/
def part (a : Option R) : Module.End K V where
  toFun X := match a with
    | none => C.expand ((C.expand.symm X).1, 0)
    | some b => (C.expand.symm X).2 b • C.root b
  map_add' X Y := by
    cases a with
    | none => simp only [map_add, Prod.fst_add]; rw [← map_add C.expand, Prod.mk_add_mk, zero_add]
    | some a => simp only [map_add, Prod.snd_add, Pi.add_apply, add_smul]
  map_smul' z X := by
    cases a with
    | none =>
      simp only [RingHom.id_apply, map_smul, Prod.smul_fst]
      rw [← map_smul C.expand, Prod.smul_mk, smul_zero]
    | some a => simp only [RingHom.id_apply, map_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_smul]

theorem part_none (X : V) : part C none X = C.expand ((C.expand.symm X).1, 0) := rfl

theorem part_some (a : R) (X : V) : part C (some a) X = (C.expand.symm X).2 a • C.root a := rfl

theorem sum_part (X : V) : ∑ a : Option R, part C a X = X := by
  rw [Fintype.sum_option, part_none]
  have h : ∑ a : R, part C (some a) X = C.expand (0, (C.expand.symm X).2) :=
    (C.roots _).symm
  rw [h, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, LinearEquiv.apply_symm_apply]

theorem bound_part {d : ℚ} {X : V} (h : C.splitBound v d X) (a : Option R) :
    C.splitBound v d (part C a X) := by
  cases a with
  | none =>
    rw [part_none, splitBound, LinearEquiv.symm_apply_apply]
    exact ⟨h.1, by simp⟩
  | some a => exact (C.splitBound_smul_root_iff v d _ a).mpr (h.2 a)

theorem bound_of_parts {d : ℚ} {X : V} (h : ∀ a, C.splitBound v d (part C a X)) :
    C.splitBound v d X := by
  rw [← sum_part C X]
  exact FixesRational.splitBound_sum C v _ (fun a _ => h a)

theorem lie_toral_root (H : ToralPoint D K) (a : R) :
    ⁅C.expand (H, 0), C.root a⁆ = H (D.datum.root a) • C.root a := by
  obtain ⟨ξ, hξ, e⟩ := C.toral H
  rw [e, Chart.root, ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie,
    PinnedOrbit.toral_bracket ξ (C.mem a), ← hξ, C.L.coordinates_apply,
    map_smul, map_smul]

theorem lie_toral_toral (H T : ToralPoint D K) :
    ⁅C.expand (H, 0), C.expand (T, 0)⁆ = 0 := by
  obtain ⟨ξ, hξ, e⟩ := C.toral H
  obtain ⟨ξ₂, -, e'⟩ := C.toral T
  have ht : toralVector C.p.toSplitPinning ξ₂ ∈ weightSpace C.p.toSplitPinning.inclusion 0 := by
    rw [← principalGrade_zero_eq_weightSpace C.p.toSplitPinning, principalGrade, ite_eq_left rfl]
    exact SubgroupFunctor.mem_range.mpr ⟨ξ₂.val, rfl⟩
  rw [e, e', ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie,
    PinnedOrbit.toral_bracket ξ ht, ← hξ]
  simp [toralLinear]


open Classical in
theorem part_toral (H : ToralPoint D K) (a : Option R) :
    part C a (C.expand (H, 0)) = if a = none then C.expand (H, 0) else 0 := by
  cases a <;> simp [part_none, part_some]

open Classical in
theorem part_root (b : R) (a : Option R) :
    part C a (C.root b) = if a = some b then C.root b else 0 := by
  cases a with
  | none => simp [part_none, Denominator.expand_symm_root]
  | some a =>
    by_cases ha : a = b
    · subst a; simp [part_some, Denominator.expand_symm_root]
    · simp [part_some, Denominator.expand_symm_root, ha]

theorem part_lie_toral (H : ToralPoint D K) (X : V) (a : Option R) :
    part C a ⁅C.expand (H, 0), X⁆ = H (wt a) • part C a X := by
  classical
  rw [← sum_part C X, lie_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases b with
  | none =>
    rw [part_none, lie_toral_toral, map_zero, part_toral]
    cases a <;> simp [wt]
  | some b =>
    rw [part_some, lie_smul, lie_toral_root, map_smul, map_smul, map_smul, part_root]
    split
    · next h => subst a; rw [wt, smul_comm]
    · simp

theorem wt_injective : Function.Injective (wt (R := R)) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · exact (D.datum.ne_zero b h.symm).elim
  · exact (D.datum.ne_zero a h).elim
  · exact congrArg some (Subtype.ext (D.datum.root.injective h))

theorem root_bracket_zero (a b : R) (h : D.datum.root b ≠ -D.datum.root a)
    (h' : ∀ c : R, D.datum.root c ≠ D.datum.root a + D.datum.root b) :
    ⁅C.root a, C.root b⁆ = 0 := by
  rw [Chart.root, Chart.root, ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie]
  have hz : ⁅C.raw a, C.raw b⁆ = 0 := by
    by_contra hn
    have hw := Lie.lie_mem_weightSpace_add C.p.toSplitPinning.inclusion (C.mem a) (C.mem b)
    have hh : C.L.weight (D.datum.root a) + C.L.weight (D.datum.root b) ∈
        GroupScheme.roots C.p.toSplitPinning.inclusion := by
      refine ⟨fun he => h ?_, fun e => hn ?_⟩
      · apply C.L.weight.injective
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
      · rw [e] at hw
        exact hw
    rw [← C.p.toSplitPinning.isRootDatum.2.1] at hh
    obtain ⟨j, hj⟩ := hh
    exact h' (C.L.index j) (C.L.weight.injective (by rw [C.L.root, map_add, hj]))
  rw [hz, map_zero, map_zero]

variable {C}

theorem val_two (P : TameGrading B) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (a : R) : ord (2 : K) = 0 := by
  simpa using addValuation_natCast P (not_dvd_two_of_good hp hr a)

theorem coroot_integral (v : ToralPoint D ℚ) (C : Chart R P) (a : R) :
    C.splitBound v 0 (C.expand (toralCoroot K a, 0)) := by
  rw [splitBound, LinearEquiv.symm_apply_apply]
  refine ⟨fun χ => ?_, by simp⟩
  rw [toralCoroot_apply, Rat.cast_zero, WithTop.coe_zero]
  exact addValuation_intCast_nonneg _

/-- Two different weights can be separated by a coroot with unit difference. -/
theorem separate (P : TameGrading B) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {a b : Option R} (hne : a ≠ b) :
    ∃ c : R, ord (toralCoroot K c (wt a) - toralCoroot K c (wt b)) = 0 := by
  match a, b with
  | none, none => exact (hne rfl).elim
  | none, some b =>
    refine ⟨b, ?_⟩
    rw [wt, wt, map_zero, zero_sub, AddValuation.map_neg, toralCoroot_apply,
      RootPairing.root_coroot_two, Int.cast_ofNat, val_two P hp hr b]
  | some a, none =>
    refine ⟨a, ?_⟩
    rw [wt, wt, map_zero, sub_zero, toralCoroot_apply, RootPairing.root_coroot_two,
      Int.cast_ofNat, val_two P hp hr a]
  | some a, some b =>
    by_cases hab : D.datum.root a = -D.datum.root b
    · refine ⟨b, ?_⟩
      rw [wt, wt, hab, map_neg, toralCoroot_apply, RootPairing.root_coroot_two, Int.cast_ofNat,
        show -(2 : K) - 2 = -(2 * 2) by ring, AddValuation.map_neg, AddValuation.map_mul,
        val_two P hp hr b, zero_add]
    have hli := RootPairing.IsReduced.linearIndependent D.datum
      (show a.val ≠ b.val from fun h => hne (congrArg some (Subtype.ext h))) hab
    have h2 : 2 ≤ Module.finrank ℤ D.X := by simpa using hli.fintype_card_le_finrank
    have h5 : 5 ≤ ringChar k := by
      have := hp.2.1
      have h4 : ringChar k ≠ 4 := fun e => absurd (e ▸ hp.1 : Nat.Prime 4) (by norm_num)
      omega
    have hdet := (D.datum.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
    have hm := D.datum.coxeterWeightIn_mem_set_of_isCrystallographic a b
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    have hprod : D.datum.coxeterWeightIn ℤ a b = D.datum.pairing a b * D.datum.pairing b a :=
      D.datum.algebraMap_coxeterWeightIn ℤ a b
    have hn : ¬ ringChar k ∣ (4 - D.datum.coxeterWeightIn ℤ a b).toNat := by
      intro hd
      have := Nat.le_of_dvd (by omega : 0 < (4 - D.datum.coxeterWeightIn ℤ a b).toNat) hd
      omega
    have hzero (z : ℤ) (h : ord (z : K) ≠ 0) : (ringChar k : ℤ) ∣ z := by
      rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
      · rw [Int.cast_natCast] at h
        exact_mod_cast (not_not.mp (mt (addValuation_natCast P (n := m)) h))
      · rw [Int.cast_neg, AddValuation.map_neg, Int.cast_natCast] at h
        rw [dvd_neg]
        exact_mod_cast (not_not.mp (mt (addValuation_natCast P (n := m)) h))
    by_contra! hf
    have h1 := hf a
    have h2' := hf b
    simp only [wt, toralCoroot_apply, RootPairing.root_coroot_eq_pairing,
      RootPairing.pairing_same, ← Int.cast_sub] at h1 h2'
    have ha := hzero _ h1
    have hb := hzero _ h2'
    apply hn
    have hd : (ringChar k : ℤ) ∣ 4 - D.datum.coxeterWeightIn ℤ a b := by
      rw [hprod, show (4 : ℤ) - D.datum.pairing a b * D.datum.pairing b a =
        2 * (2 - D.datum.pairing b a) - (D.datum.pairing a b - 2) * D.datum.pairing b a by ring]
      exact dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_left hb _)
    have e : ((4 - D.datum.coxeterWeightIn ℤ a b).toNat : ℤ) =
        4 - D.datum.coxeterWeightIn ℤ a b := Int.toNat_of_nonneg (by omega)
    rw [← e] at hd
    exact_mod_cast hd

section Bounds

variable {d e : ℚ}

theorem bound_scale {X : V} (c : K) (hc : 0 ≤ ord c) (h : C.splitBound v d X) :
    C.splitBound v d (c • X) :=
  FixesRational.splitBound_smul C v (d := d) (d' := d) (X := X) c (by simpa using hc) h

theorem bound_cancel {X : V} {c : K} (hc : ord c = 0) (h : C.splitBound v d (c • X)) :
    C.splitBound v d X := by
  have hn := ne_zero_of_addValuation_eq_zero hc
  have h' := bound_scale (C := C) (X := c • X) c⁻¹ (by rw [AddValuation.map_inv, hc, neg_zero]) h
  rwa [inv_smul_smul₀ hn] at h'

theorem bound_neg {X : V} (h : C.splitBound v d X) : C.splitBound v d (-X) := by
  simpa only [neg_one_smul] using bound_scale (C := C) (X := X) (-1 : K) (by simp) h

theorem bound_sub {X Y : V} (h : C.splitBound v d X) (h' : C.splitBound v d Y) :
    C.splitBound v d (X - Y) := by
  rw [sub_eq_add_neg]
  exact FixesRational.splitBound_add C v h (bound_neg h')

/-- Root brackets are integral at the sum of the two root depths and have
only the character equal to the sum of their characters. -/
theorem root_pair (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (v : ToralPoint D ℚ) (a b : R) :
    C.splitBound v (v (D.datum.root a) + v (D.datum.root b)) ⁅C.root a, C.root b⁆ ∧
    ∀ m : Option R, wt m ≠ D.datum.root a + D.datum.root b →
      part C m ⁅C.root a, C.root b⁆ = 0 := by
  classical
  obtain ⟨S, hS, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hC
  by_cases hop : D.datum.root b = -D.datum.root a
  · obtain ⟨n, -, -, hn, -⟩ := exists_bracket_normalized_opposite hp hr hC hS hop
    rw [hn, ← Int.cast_smul_eq_zsmul K, hop, map_neg, add_neg_cancel, add_neg_cancel]
    refine ⟨bound_scale (C := C) (n : K) (addValuation_intCast_nonneg n) (coroot_integral v C a), fun m hm => ?_⟩
    rw [map_smul, part_toral, ite_eq_right (show m ≠ none from fun he => hm (by rw [he, wt])), smul_zero]
  by_cases hd : ∃ c : R, D.datum.root c = D.datum.root a + D.datum.root b
  · obtain ⟨c, hc⟩ := hd
    obtain ⟨n, hn, -⟩ := exists_bracket_normalized hp hr hC hS hc
    rw [hn, ← Int.cast_smul_eq_zsmul K, ← map_add, ← hc]
    refine ⟨bound_scale (C := C) (n : K) (addValuation_intCast_nonneg n) ((C.splitBound_root_iff v _ c).mpr le_rfl),
      fun m hm => ?_⟩
    rw [map_smul, part_root, ite_eq_right (show m ≠ some c from fun he => hm (by rw [he, wt])), smul_zero]
  rw [root_bracket_zero C a b hop (not_exists.mp hd)]
  exact ⟨FixesRational.splitBound_zero C _ _, fun _ _ => map_zero _⟩

/-- In the component of a bracket only decompositions of that character matter. -/
theorem bound_lie_component {X Y : V} (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (m : Option R) (ht : part C none X = 0)
    (h : ∀ (a : R) (b : Option R), wt m = D.datum.root a + wt b →
      part C (some a) X ≠ 0 → part C b Y ≠ 0 →
      C.splitBound v d (part C (some a) X) ∧ C.splitBound v e (part C b Y)) :
    C.splitBound v (d + e) (part C m ⁅X, Y⁆) := by
  classical
  rw [← sum_part C X, ← sum_part C Y, sum_lie, map_sum]
  apply FixesRational.splitBound_sum C v
  rintro (_ | a) _
  · rw [ht, zero_lie, map_zero]
    exact FixesRational.splitBound_zero C _ _
  rw [lie_sum, map_sum]
  apply FixesRational.splitBound_sum C v
  intro b _
  by_cases ha : part C (some a) X = 0
  · rw [ha, zero_lie, map_zero]
    exact FixesRational.splitBound_zero C _ _
  by_cases hb : part C b Y = 0
  · rw [hb, lie_zero, map_zero]
    exact FixesRational.splitBound_zero C _ _
  have hscale {Z : V} (hz : C.splitBound v (v (D.datum.root a) + e) Z)
      (hx : C.splitBound v d (part C (some a) X)) :
      C.splitBound v (d + e) ((C.expand.symm X).2 a • Z) := by
    rw [part_some, splitBound_smul_root_iff] at hx
    exact FixesRational.splitBound_smul C v _ (by
      rw [add_sub_add_right_eq_sub]; exact hx) hz
  cases b with
  | none =>
    rw [← lie_skew, part_none C Y, part_some C a X, lie_smul, lie_toral_root, map_neg,
      map_smul, map_smul, part_root]
    split
    · next he =>
      obtain ⟨hx, hy⟩ := h a none (by rw [he, wt, wt, add_zero]) ha hb
      rw [part_none, splitBound, LinearEquiv.symm_apply_apply] at hy
      apply bound_neg
      refine hscale ?_ hx
      rw [splitBound_smul_root_iff, rootDepth, add_sub_cancel_left]
      exact hy.1 _
    · simp only [smul_zero, neg_zero]
      exact FixesRational.splitBound_zero C _ _
  | some b =>
    obtain ⟨hz, hzero⟩ := root_pair hp hr hC v a b
    rw [part_some C a X, part_some C b Y, smul_lie, lie_smul, map_smul, map_smul]
    by_cases he : wt m = D.datum.root a + D.datum.root b
    · obtain ⟨hx, hy⟩ := h a (some b) he ha hb
      rw [part_some, splitBound_smul_root_iff] at hy
      refine hscale ?_ hx
      refine FixesRational.splitBound_smul C v _ ?_ (bound_part C hz m)
      rw [add_sub_add_left_eq_sub]
      exact hy
    · rw [hzero _ he, smul_zero, smul_zero]
      exact FixesRational.splitBound_zero C _ _

end Bounds

end Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest
