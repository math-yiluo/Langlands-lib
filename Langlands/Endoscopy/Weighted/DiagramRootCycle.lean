import Langlands.Endoscopy.Nonstandard.PairedRootData
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Restriction of roots to the invariant cocharacters of a based automorphism -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard GroupScheme.BasedBorelExponent Function
open scoped Classical

/-- The automorphism used to form root cycles. Only its permutation of the
roots has to have finite order. -/
structure DiagramRootCycle (D : BasedDatum.{0,0,0}) where
  θ : D.datum.Aut
  based : ∀ i, i ∈ D.base.support ↔ θ.indexEquiv i ∈ D.base.support

namespace DiagramRootCycle

variable {D : BasedDatum.{0,0,0}} (C : DiagramRootCycle D)

abbrev perm : Equiv.Perm D.I := C.θ.indexEquiv

/-- Invariance under the covariant action on cocharacters. -/
def Fixed (x : D.Y) : Prop := C.θ.coweightEquiv.symm x = x

/-- The orbit without repetitions, even for a fixed root. -/
def orbit (i : D.I) : Finset D.I :=
  let := Fintype.ofFinite D.I
  Finset.univ.filter (C.perm.SameCycle i)

@[simp] theorem mem_orbit {i a : D.I} : a ∈ C.orbit i ↔ C.perm.SameCycle i a := by
  simp [orbit]

theorem self_mem (i : D.I) : i ∈ C.orbit i := C.mem_orbit.mpr .rfl

theorem regular : ∃ x, C.Fixed x ∧ ∀ i, D.datum.root' i x ≠ 0 := by
  let := Fintype.ofFinite D.I
  refine ⟨positiveCorootSum D.datum D.base, ?_,
    pairing_root_positiveCorootSum_ne_zero D.datum D.base⟩
  apply C.θ.coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (positiveCorootSum_coweightMap D.base D.base C.θ C.based).symm

theorem restrict_eq {i j : D.I} (h : C.perm.SameCycle i j) {x : D.Y} (hx : C.Fixed x) :
    D.datum.root' j x = D.datum.root' i x := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  change D.datum.root' (C.perm^[k] i) x = _
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    have e := C.θ.root'_coweightEquiv (C.perm^[k] i) x
    rw [show C.θ.coweightEquiv.symm x = x from hx] at e
    exact e.trans ih

/-- The sum of coroots over one cycle. -/
def corootSum (i : D.I) : D.Y := ∑ a ∈ C.orbit i, D.datum.coroot a

theorem corootSum_fixed (i : D.I) : C.Fixed (C.corootSum i) := by
  unfold Fixed corootSum
  rw [map_sum]
  refine Finset.sum_equiv C.perm (fun a => by simp) fun a _ => ?_
  rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply]
  simp [perm]

theorem column_eq {i b : D.I} (hb : b ∈ C.orbit i) :
    ∑ a ∈ C.orbit i, D.datum.pairing a b = ∑ a ∈ C.orbit i, D.datum.pairing a i := by
  obtain ⟨k,rfl⟩ := (C.mem_orbit.mp hb).exists_nat_pow_eq
  clear hb
  change ∑ a ∈ C.orbit i, D.datum.pairing a (C.perm^[k] i) = _
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    refine Eq.trans ?_ ih
    symm
    exact Finset.sum_equiv C.perm (fun a => by simp) fun _ _ => C.θ.toHom.pairing.symm

theorem column_pos (i : D.I) : 0 < ∑ a ∈ C.orbit i, D.datum.pairing a i := by
  let := Fintype.ofFinite D.I
  let s := ∑ j ∈ C.orbit i, D.datum.root j
  have hs : s ≠ 0 := by
    obtain ⟨x,hx,hreg⟩ := C.regular
    intro e
    have h : D.datum.toLinearMap s x = (C.orbit i).card • D.datum.root' i x := by
      unfold s
      rw [← Finset.sum_const, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j hj => C.restrict_eq (C.mem_orbit.mp hj) hx
    rw [e, map_zero, LinearMap.zero_apply, nsmul_eq_mul] at h
    have hc := Finset.card_pos.mpr (show (C.orbit i).Nonempty from ⟨i,C.self_mem i⟩)
    exact mul_ne_zero (Int.ofNat_ne_zero.mpr hc.ne') (hreg i) h.symm
  have hspan : s ∈ D.datum.rootSpan ℤ :=
    Submodule.sum_mem _ fun j _ => Submodule.subset_span (Set.mem_range_self _)
  have hp := D.datum.rootForm_pos_of_ne_zero hspan hs
  by_contra! hn
  apply hp.not_ge
  unfold s
  rw [map_sum (D.datum.RootForm _)]
  refine Finset.sum_nonpos fun b hb => ?_
  have hn' := (C.column_eq hb).le.trans hn
  have hneg := mul_nonpos_of_nonpos_of_nonneg hn' (D.datum.zero_le_rootForm (D.datum.root b))
  rw [Finset.sum_mul] at hneg
  refine nonpos_of_mul_nonpos_right ?_ (show (0 : ℤ) < 2 by decide)
  rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) hneg
  exact (D.datum.posRootForm ℤ).two_mul_apply_root_root a b

theorem corootSum_pos (i : D.I) : 0 < D.datum.root' i (C.corootSum i) := by
  have h : 0 < ∑ b ∈ C.orbit i, ∑ a ∈ C.orbit i, D.datum.pairing a b :=
    Finset.sum_pos (fun b hb => (C.column_eq hb).symm ▸ C.column_pos i) ⟨i,C.self_mem i⟩
  rw [Finset.sum_comm] at h
  by_contra! hn
  apply h.not_ge
  refine Finset.sum_nonpos fun a ha => ?_
  have hle := (C.restrict_eq (C.mem_orbit.mp ha) (C.corootSum_fixed i)).le.trans hn
  rw [corootSum, map_sum] at hle
  exact hle

/-- A positive integral multiple on the invariant lattice gives a positive
Cartan entry with some translate of the smaller root. -/
theorem positive_pair {i j : D.I} {m : ℤ} (hm : 0 < m)
    (he : ∀ x, C.Fixed x → D.datum.root' j x = m * D.datum.root' i x) :
    ∃ b ∈ C.orbit i, 0 < D.datum.pairingIn ℤ j b := by
  have hp := mul_pos hm (C.corootSum_pos i)
  rw [← he _ (C.corootSum_fixed i), corootSum, map_sum] at hp
  by_contra! hn
  apply hp.not_ge
  refine Finset.sum_nonpos fun b hb => ?_
  change D.datum.pairing j b ≤ 0
  rw [← D.datum.algebraMap_pairingIn ℤ]
  exact hn b hb

theorem sameCycle_iff {i j : D.I} :
    C.perm.SameCycle i j ↔ ∀ x, C.Fixed x → D.datum.root' j x = D.datum.root' i x := by
  let := Fintype.ofFinite D.I
  refine ⟨fun h _ => C.restrict_eq h, fun he => ?_⟩
  obtain ⟨b,hb,hp⟩ := C.positive_pair (i := i) (j := j) (m := 1) (by decide)
    (fun x hx => by rw [one_mul, he x hx])
  by_cases hj : j = b
  · exact hj.symm ▸ C.mem_orbit.mp hb
  obtain ⟨c,hc⟩ := D.datum.root_sub_root_mem_of_pairingIn_pos hp hj
  obtain ⟨x,hx,hreg⟩ := C.regular
  apply (hreg c).elim
  change D.datum.toLinearMap (D.datum.root c) x = 0
  rw [hc,map_sub,LinearMap.sub_apply]
  change D.datum.root' j x - D.datum.root' b x = 0
  rw [he x hx, C.restrict_eq (C.mem_orbit.mp hb) hx, sub_self]

end DiagramRootCycle
end Langlands.Endoscopy.Weighted
