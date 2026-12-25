import Langlands.Stabilization.Global.DihedralClass
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Comparison of the class sum with the dihedral multiplicities -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global

namespace Langlands.Stabilization.Global
open Coefficient HeckeSpectrum Dihedral
universe i k z

private theorem fiberSum {α β : Type*} (p : α → β) (u : α →₀ ℂ) (c : β) (s : Finset α)
    (hs : ∀ a ∈ s, p a = c) (hu : ∀ a ∈ u.support, p a = c → a ∈ s) :
    Finsupp.mapDomain p u c = ∑ a ∈ s, u a := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  refine Finset.sum_subset (fun a ha => ?_) (fun a ha h => ?_)
  · obtain ⟨hm, he⟩ := Finset.mem_filter.mp ha
    exact hu a hm he
  · by_contra hne
    exact h (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hs a ha⟩)

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {D : Type i} {B : HeckeSystem X D} {e : D} {c : Dihedral.Class X}
  {S : Finset (FinitePlace F)} {f : X.Level S}

private theorem twoClasses (P : Pair B e c) (I A : X.U.ClassParts X.D) (T : B.Classes)
    (h : B.ClassIdentity id (I - A) T) (hS : X.V ⊆ S) (g : B.Tests)
    (hm : B.Matching S f g) (ho : P.Only T S g) (hi : B.iota e = 1 / 4) :
    I (includeLevel f) c - A (includeLevel f) c = (T e (g e) P.first + T e (g e) P.second) / 4 := by
  have ht := h S hS f g hm
  rw [Finsupp.mapDomain_id] at ht
  have hc := DFunLike.congr_fun ht c
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem e ho.1] at hc
  · have hpair : (B.M e).classTerm id (T e (g e)) c = T e (g e) P.first + T e (g e) P.second := by
      unfold HeckeMatching.classTerm
      rw [fiberSum _ _ _ {P.first, P.second}]
      · simp [P.distinct]
      · intro a ha
        apply ((B.M e).T.transfer.property a c).mpr
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact P.image
        · rw [Finset.mem_singleton.mp ha]
          exact P.image_inv
      · intro a ha hrel
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          ho.2.1 a ha (((B.M e).T.transfer.property a c).mp hrel)
    rw [Finsupp.smul_apply, smul_eq_mul, hpair, hi] at hc
    exact hc.trans (by ring)
  · intro d hd hne
    have hz : (B.M d).classTerm id (T d (g d)) c = 0 := by
      unfold HeckeMatching.classTerm
      rw [fiberSum _ _ _ ∅ (by simp), Finset.sum_empty]
      intro a ha hrel
      exact (ho.2.2 d hd hne a ha (((B.M d).T.transfer.property a c).mp hrel)).elim
    rw [Finsupp.smul_apply, hz, smul_zero]

private theorem signWeight (R : PacketTest.{k,z} X S f) (a : ∀ v, R.label v) :
    (R.multiplicity a : ℂ) = (1 + ∏ v, R.sign v (a v)) / 2 := by
  have hs : (∏ v, R.sign v (a v)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    simp [R.square]
  unfold PacketTest.multiplicity
  rcases sq_eq_one_iff.mp hs with h | h <;> rw [h] <;> norm_num

private theorem packetSum (R : PacketTest.{k,z} X S f) :
    R.discrete = (R.unsigned + R.signed) / 2 := by
  unfold PacketTest.discrete PacketTest.unsigned PacketTest.signed
  rw [Fintype.prod_sum, Fintype.prod_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [signWeight, Finset.prod_mul_distrib]
  ring

theorem dihedralClass : DihedralClassStatement.{i,k,z} := by
  intro h F _ _ X D B e c P I A T hI S hS f g hm ho R
  have hi : B.iota e = 1 / 4 := by
    obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := (h P.E P.quadratic).2 P.datum P.coordinates
    rw [P.coefficient, he]
    norm_num
  have hx := twoClasses P I A T hI hS g hm ho hi
  have hr := packetSum R
  refine ⟨hi, hx, signWeight R, hr, ?_, ?_⟩
  · linear_combination hx - hr
  · intro hab
    constructor
    · intro he
      linear_combination he - hx + hr - hab / 4
    · intro he
      linear_combination he + hx - hr + hab / 4

end Langlands.Stabilization.Global
