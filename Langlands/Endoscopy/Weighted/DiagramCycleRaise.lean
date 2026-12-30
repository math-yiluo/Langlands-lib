import Langlands.Endoscopy.Weighted.DiagramCycleReflection
import Mathlib.LinearAlgebra.RootSystem.Chain
import Mathlib.Algebra.Lie.Basic

/-! # Raising a fixed root vector along an orthogonal orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramRootCycle
open Nonstandard Function
open scoped Classical

variable {D : BasedDatum.{0,0,0}} {L : Type*} [LieRing L]

/-- The data used by the height induction. In a split Lie algebra `V` consists
of the nonzero vectors on each root line and `X` extends the pinning. -/
structure Raising (D : BasedDatum.{0,0,0}) (L : Type*) [LieRing L] where
  V : D.I → Set L
  X : D.I → L
  mem : ∀ a, X a ∈ V a
  bracket : ∀ {a b c}, D.datum.root c = D.datum.root a + D.datum.root b →
    ∀ v ∈ V b, ⁅X a,v⁆ ∈ V c
  vanish : ∀ {a b}, D.datum.root a + D.datum.root b ≠ 0 →
    D.datum.root a + D.datum.root b ∉ Set.range D.datum.root → ⁅X a,X b⁆ = 0

namespace Raising
variable (T : Raising D L) {C : DiagramRootCycle D} {i : D.I}

theorem raise_string {a j : D.I} (ha : a ∈ D.base.support) (hj : D.base.IsPos j)
    (hp : D.datum.pairing j a < 0) {v : L} (hv : v ∈ T.V j) :
    (fun w => ⁅T.X a,w⁆)^[(-D.datum.pairing j a).toNat] v ∈
      T.V (D.datum.reflectionPerm a j) := by
  let := Fintype.ofFinite D.I
  have hne : D.datum.root j ≠ -D.datum.root a := by
    intro he
    rw [← D.datum.reflection_apply_self,← D.datum.root_reflectionPerm] at he
    rw [D.datum.root.injective he] at hj
    exact (RootPairing.Base.IsPos.neg_iff_not D.base a).mp hj (D.base.isPos_of_mem_support ha)
  have hadd := D.datum.root_add_root_mem_of_pairingIn_neg (by rwa [pairingInt]) hne
  rw [add_comm] at hadd
  have hli := D.datum.linearIndependent_of_add_mem_range_root' hadd
  have hd := D.datum.chainBotCoeff_sub_chainTopCoeff hli
  rw [pairingInt] at hd
  have step (n : ℕ) (hn : n ≤ D.datum.chainTopCoeff a j) (k : D.I)
      (hk : D.datum.root k = D.datum.root j + n • D.datum.root a) :
      (fun w => ⁅T.X a,w⁆)^[n] v ∈ T.V k := by
    induction n generalizing k with
    | zero =>
      simp only [zero_smul,add_zero] at hk
      rw [D.datum.root.injective hk]
      exact hv
    | succ n ih =>
      have hn' := (Nat.le_succ n).trans hn
      obtain ⟨b,hb⟩ := (D.datum.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli).mpr hn'
      rw [iterate_succ_apply']
      exact T.bracket (a := a) (by rw [hk,hb,add_smul,one_smul]; abel) _ (ih hn' b hb)
  apply step _ (by omega)
  rw [D.datum.root_reflectionPerm,D.datum.reflection_apply_root,← natCast_zsmul,
    Int.toNat_of_nonneg (by omega), neg_smul, sub_eq_add_neg]

/-- Raise by the full Cartan multiplicity against the initial root. -/
def lift (i : D.I) (v : L) (a : D.I) : L :=
  (fun w => ⁅T.X a,w⁆)^[(D.datum.pairing i a).toNat] v

open Descent

theorem raise_all (R : C.Descent i) (hi : D.base.IsPos i) (hn : i ∉ D.base.support)
    (l : List D.I) (hl : l.Nodup) (hs : l.toFinset ⊆ C.orbit R.pivot)
    {j : D.I} (hj : D.datum.root j = reflect D l.toFinset (D.datum.root i))
    {v : L} (hv : v ∈ T.V j) : l.foldl (T.lift i) v ∈ T.V i := by
  induction l generalizing j v with
  | nil =>
    simp only [List.toFinset_nil,reflect,Finset.sum_empty,sub_zero] at hj
    rwa [D.datum.root.injective hj] at hv
  | cons a l ih =>
    rw [List.toFinset_cons] at hs hj
    have ha := Finset.insert_subset_iff.mp hs
    have hap := C.simple_of_cycle R.simple (C.mem_orbit.mp ha.1)
    have hp := (R.positive_height hi hn hs hj).1
    have he : D.datum.pairing j a = -D.datum.pairing i a := by
      change D.datum.coroot' a (D.datum.root j) = _
      rw [hj,R.coroot_in hs (Finset.mem_insert_self _ _)]
      rfl
    have hneg : D.datum.pairing j a < 0 := by rw [he]; exact neg_neg_of_pos (R.pos _ ha.1)
    have hw := T.raise_string hap hp hneg hv
    rw [he,neg_neg] at hw
    rw [List.nodup_cons] at hl
    refine ih hl.2 ha.2 (j := D.datum.reflectionPerm a j) ?_ hw
    rw [D.datum.root_reflectionPerm,hj,R.reflect_insert ha.2 ha.1 (by simpa using hl.1),
      D.datum.reflection_same]

theorem commute (R : C.Descent i) {a b : D.I} (ha : a ∈ C.orbit R.pivot)
    (hb : b ∈ C.orbit R.pivot) (v : L) :
    T.lift i (T.lift i v a) b = T.lift i (T.lift i v b) a := by
  by_cases hab : a = b
  · rw [hab]
  have h : C.perm.SameCycle a b := (C.mem_orbit.mp ha).symm.trans (C.mem_orbit.mp hb)
  have hz : ⁅T.X a,T.X b⁆ = 0 := by
    apply T.vanish
    · intro he
      have hh := R.orthogonal a ha b hb hab
      change D.datum.coroot' b (D.datum.root a) = 0 at hh
      rw [eq_neg_of_add_eq_zero_left he,map_neg,D.datum.coroot_root_two] at hh
      contradiction
    · rintro ⟨c,hc⟩
      have hp := C.pairing_of_sum h hc
      rw [R.orthogonal b hb a ha (Ne.symm hab)] at hp
      contradiction
  have hm : Function.Commute (fun w : L => ⁅T.X b,w⁆) (fun w : L => ⁅T.X a,w⁆) := by
    intro w
    have e := leibniz_lie (T.X a) (T.X b) w
    rw [hz,zero_lie,zero_add] at e
    exact e.symm
  exact hm.iterate_iterate _ _ v

variable (A : L → L) (hA : ∀ v w, A ⁅v,w⁆ = ⁅A v,A w⁆)
  (hX : ∀ a ∈ D.base.support, A (T.X a) = T.X (C.perm a))

include hA hX in
theorem map_all (R : C.Descent i) (hi : C.perm i = i) (l : List D.I)
    (hs : l.toFinset ⊆ C.orbit R.pivot) (v : L) :
    A (l.foldl (T.lift i) v) = (l.map C.perm).foldl (T.lift i) (A v) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [List.toFinset_cons,Finset.insert_subset_iff] at hs
    have ha := C.simple_of_cycle R.simple (C.mem_orbit.mp hs.1)
    have e : Semiconj A (fun w : L => ⁅T.X a,w⁆) (fun w : L => ⁅T.X (C.perm a),w⁆) := by
      intro w
      rw [hA,hX _ ha]
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih hs.2]
    have hp : D.datum.pairing i (C.perm a) = D.datum.pairing i a :=
      C.pairing_eq_of_fixed hi (by simp; exact .rfl)
    have eh : A (T.lift i v a) = T.lift i (A v) (C.perm a) := by
      rw [lift,lift,hp]
      exact e.iterate_right _ v
    rw [eh]

include hA hX in
theorem fixed_vector (hi : C.perm i = i) (hp : D.base.IsPos i) (hn : ¬ C.Exchanged i) :
    ∃ v ∈ T.V i, A v = v := by
  induction h : (D.base.height i).toNat using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases ha : i ∈ D.base.support
    · exact ⟨T.X i,T.mem i,(hX i ha).trans (congrArg T.X hi)⟩
    obtain ⟨R⟩ := C.exists_descent hi hp hn
    obtain ⟨j,hj⟩ := R.exists_root (Finset.Subset.refl _) i
    obtain ⟨hp',hlt⟩ := R.lower hp ha hj
    have hlt' : (D.base.height j).toNat < n := by
      change 0 < D.base.height j at hp'
      omega
    obtain ⟨v,hv,hA'⟩ := ih _ hlt' (R.fixed hi hj) hp' (R.not_exchanged hn hj) rfl
    let l := (C.orbit R.pivot).toList
    have hl : l.Nodup := Finset.nodup_toList _
    have he : l.toFinset = C.orbit R.pivot := Finset.toList_toFinset _
    have hs := he.subset
    refine ⟨l.foldl (T.lift i) v,T.raise_all R hp ha l hl hs (by rw [he]; exact hj) hv,?_⟩
    rw [T.map_all A hA hX R hi l hs,hA']
    have hperm : l.Perm (l.map C.perm) := by
      apply (List.perm_ext_iff_of_nodup hl (hl.map C.perm.injective)).mpr
      intro a
      rw [List.mem_map]
      constructor
      · intro ha
        exact ⟨C.perm.symm a,by simpa [l] using ha,C.perm.apply_symm_apply _⟩
      · rintro ⟨b,hb,rfl⟩
        simpa [l] using hb
    symm
    exact hperm.foldl_eq' (fun a ha b hb w => T.commute R (hs (List.mem_toFinset.mpr ha))
      (hs (List.mem_toFinset.mpr hb)) w) v

end Raising
end Langlands.Endoscopy.Weighted.DiagramRootCycle
