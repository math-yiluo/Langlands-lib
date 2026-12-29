import Langlands.Endoscopy.Weighted.FacetSplitRealizationProof
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.Endoscopy.Weighted.ParameterPrimeProof
import Langlands.Endoscopy.Weighted.PinnedRoots
import Langlands.Endoscopy.Weighted.FacetWordIntegrality
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Torus.ToralCoordinates

/-! # Lie brackets on the geometric split filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

namespace SubsystemMotion

variable {D : BasedDatum.{i,x,y}} {U R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {W : Words U} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

attribute [local instance] splitAffineBaseChange affineBaseChange rootsFinite
  relationsFinite relationsSplitFinite

theorem ord_int (A : FieldFrame k F) {n : ℤ} (hn : (n : kbar) ≠ 0) : ν (n : K) = 0 := by
  have h : ¬ ringChar k ∣ n.natAbs := by
    intro h
    have h0 := (ringChar.spec k n.natAbs).mpr h
    have h0' := congrArg (algebraMap k kbar) h0
    rw [map_natCast, map_zero] at h0'
    apply hn
    rcases Int.natAbs_eq n with e | e <;> rw [e] <;>
      simp only [Int.cast_neg, Int.cast_natCast, h0', neg_zero]
  have hv := LocalField.algebraicExtensionAddValuation_base_of_ord_eq F K
    (x := (n.natAbs : F)) (n := 0) (by simpa using A.ord_natCast n.natAbs h)
  rw [map_natCast] at hv
  rcases Int.natAbs_eq n with e | e <;> rw [e] <;> simpa using hv

theorem unit_opposite (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) {a b : R} (hb : D.datum.root b = -D.datum.root a) :
    ∃ z : K, ν z = 0 ∧ ⁅C.root a, C.root b⁆ = z • C.expand (toralCoroot K a, 0) := by
  obtain ⟨S, hS, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hC
  obtain ⟨n, -, hn, he, -⟩ := exists_bracket_normalized_opposite hp hr hC hS hb
  exact ⟨n, ord_int A hn, by rwa [Int.cast_smul_eq_zsmul]⟩

theorem unit_triple (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) {a b c : R} (hc : D.datum.root c = D.datum.root a + D.datum.root b) :
    ∃ z : K, ν z = 0 ∧ ⁅C.root a, C.root b⁆ = z • C.root c := by
  obtain ⟨S, hS, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hC
  obtain ⟨n, he, he'⟩ := exists_bracket_normalized hp hr hC hS hc
  refine ⟨n, ord_int A ?_, by rwa [Int.cast_smul_eq_zsmul]⟩
  intro hn
  apply S.raw_lie_ne_zero (five_le_of_good hp hr hc) _ hc
  · apply S.lie_raw_of_root
    rw [map_zero, he', ← Int.cast_smul_eq_zsmul kbar, hn, zero_smul]
  · intro a' b' hb
    obtain ⟨q, -, hq, -, ht⟩ := exists_bracket_normalized_opposite hp hr hC hS hb
    refine ⟨q, hq, S.lie_raw_of_root ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, Int.cast_smul_eq_zsmul]
    exact ht

theorem toral_root (C : Chart R P) (X : ToralPoint D K) (a : R) :
    ⁅C.expand (X, 0), C.root a⁆ = X (D.datum.root a) • C.root a := by
  obtain ⟨ξ, hξ, he⟩ := C.toral X
  have h := hξ (C.L.weight (D.datum.root a))
  rw [C.L.coordinates_apply] at h
  unfold Chart.root
  rw [he, ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie,
    PinnedOrbit.toral_bracket ξ (C.mem a), ← h, map_smul, map_smul]

theorem toral_toral (C : Chart R P) (X Y : ToralPoint D K) :
    ⁅C.expand (X, 0), C.expand (Y, 0)⁆ = 0 := by
  obtain ⟨ξ, -, he⟩ := C.toral X
  obtain ⟨ζ, -, he'⟩ := C.toral Y
  have hz : toralVector C.p.toSplitPinning ζ ∈ weightSpace C.p.toSplitPinning.inclusion 0 :=
    Lie.targetMap_mem_weightSpace_zero _ ζ
  rw [he, he', ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie,
    PinnedOrbit.toral_bracket ξ hz, ToralCoordinates.characterValue_zero_snd,
    zero_smul, map_zero, map_zero]

theorem bracket_zero (C : Chart R P) (a b : R) (h : D.datum.root b ≠ -D.datum.root a)
    (hs : ¬ ∃ c : R, D.datum.root c = D.datum.root a + D.datum.root b) :
    ⁅C.root a, C.root b⁆ = 0 := by
  have hz : ⁅C.raw a, C.raw b⁆ = 0 := by
    by_contra hn
    have hw := Lie.lie_mem_weightSpace_add C.p.toSplitPinning.inclusion (C.mem a) (C.mem b)
    rw [← map_add] at hw
    have hr : C.L.weight (D.datum.root a + D.datum.root b) ∈ roots C.p.toSplitPinning.inclusion := by
      refine ⟨?_, fun e => hn (by rwa [e, Submodule.mem_bot] at hw)⟩
      intro e
      exact h (eq_neg_of_add_eq_zero_right (C.L.weight.injective (e.trans (map_zero _).symm)))
    rw [← C.p.toSplitPinning.isRootDatum.2.1] at hr
    obtain ⟨j, hj⟩ := hr
    exact hs ⟨C.L.index j, C.L.weight.injective ((C.L.root j).trans hj)⟩
  unfold Chart.root
  rw [← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie, hz, map_zero, map_zero]

open FixesRational

theorem splitBound_coroot (C : Chart R P) (v : ToralPoint D ℚ) (a : R) :
    C.splitBound v 0 (C.expand (toralCoroot K a, 0)) := by
  unfold Chart.splitBound
  rw [LinearEquiv.symm_apply_apply]
  refine ⟨fun χ => ?_, fun b => by simp⟩
  rw [toralCoroot_apply, Rat.cast_zero, WithTop.coe_zero]
  exact zero_le_addValuation_intCast _ _

theorem depth_coroot_le_zero (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {v : ToralPoint D ℚ} {d : ℚ} {a : R}
    (h : C.splitBound v d (C.expand (toralCoroot K a, 0))) : d ≤ 0 := by
  have ht := h.1 (D.datum.root a)
  rw [LinearEquiv.symm_apply_apply, toralCoroot_apply, RootPairing.root_coroot_two,
    ord_int A (n := 2) (by simpa using two_ne_zero_bar hp hr a),
    ← WithTop.coe_zero, WithTop.coe_le_coe, Rat.cast_nonpos] at ht
  exact ht

theorem decompose (C : Chart R P) (X : Additive (lieKernel C.G K)) :
    X = C.expand ((C.expand.symm X).1, 0) + ∑ a : R, (C.expand.symm X).2 a • C.root a := by
  have e : C.expand (0, (C.expand.symm X).2) =
      ∑ a : R, (C.expand.symm X).2 a • C.root a := C.roots _
  rw [← e, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
    LinearEquiv.apply_symm_apply]

section Brackets

variable (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
  (hC : C.NormalizedBy W) (v : ToralPoint D ℚ)

include hp hr hC in
theorem splitBound_root_pair (a b : R) :
    C.splitBound v (v (D.datum.root a) + v (D.datum.root b)) ⁅C.root a, C.root b⁆ := by
  by_cases h : D.datum.root b = -D.datum.root a
  · obtain ⟨z, hz, he⟩ := unit_opposite hp hr hC h
    rw [he, h, map_neg, add_neg_cancel]
    exact splitBound_smul C v z (by simp [hz]) (splitBound_coroot C v a)
  by_cases hs : ∃ c : R, D.datum.root c = D.datum.root a + D.datum.root b
  · obtain ⟨c, hc⟩ := hs
    obtain ⟨z, hz, he⟩ := unit_triple hp hr hC hc
    rw [he, C.splitBound_smul_root_iff, rootDepth, hc, map_add, sub_self, hz]
    simp
  rw [bracket_zero C a b h hs]
  exact splitBound_zero _ _ _

private theorem toral_pair (C : Chart R P) {X : ToralPoint D K} {d e : ℚ} {c : K}
    {a : R} (hX : ∀ χ, ((d : ℝ) : WithTop ℝ) ≤ ν (X χ))
    (hc : ((rootDepth v e a : ℝ) : WithTop ℝ) ≤ ν c) :
    C.splitBound v (d + e) ⁅C.expand (X, 0), c • C.root a⁆ := by
  rw [lie_smul, toral_root]
  apply splitBound_smul C v (d := d + v (D.datum.root a))
  · rwa [show d + e - (d + v (D.datum.root a)) = rootDepth v e a by unfold rootDepth; ring]
  · rw [C.splitBound_smul_root_iff, rootDepth, add_sub_cancel_right]
    exact hX _

include hp hr hC in
/-- The Lie bracket adds the two input depths. -/
theorem splitBound_lie {d e : ℚ} {X Y : Additive (lieKernel C.G K)}
    (hX : C.splitBound v d X) (hY : C.splitBound v e Y) :
    C.splitBound v (d + e) ⁅X, Y⁆ := by
  rw [decompose C X, decompose C Y, add_lie, lie_add, toral_toral, zero_add, lie_sum,
    sum_lie]
  refine splitBound_add C v (splitBound_sum C v _ fun a _ => toral_pair v C hX.1 (hY.2 a))
    (splitBound_sum C v _ fun a _ => ?_)
  rw [lie_add, lie_sum]
  refine splitBound_add C v ?_ (splitBound_sum C v _ fun b _ => ?_)
  · rw [← lie_skew, ← neg_one_smul K, add_comm d e]
    exact splitBound_smul C v (-1 : K) (by simp [AddValuation.map_neg])
      (toral_pair v C hY.1 (hX.2 a))
  · rw [smul_lie, lie_smul]
    apply splitBound_smul C v (d := v (D.datum.root a) + e)
    · rw [add_sub_add_right_eq_sub]
      exact hX.2 a
    refine splitBound_smul C v _ ?_ (splitBound_root_pair hp hr hC v a b)
    rw [add_sub_add_left_eq_sub]
    exact hY.2 b

end Brackets

end SubsystemMotion
end Langlands.Endoscopy.Weighted.Facet
