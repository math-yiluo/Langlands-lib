import Langlands.Endoscopy.Classical.OrthogonalIdentitySubgroup
import Langlands.Endoscopy.Classical.EvenOrthogonalRationalComparison

/-! # The connected comparison inside even orthogonal groups -/

noncomputable section
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.ClassicalTits.Even
open CoTempered Aubert.General
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel
open scoped EvenOrthogonal.MatrixModel.PadicPoints PadicFull
attribute [local instance] SplitBC.padic_charZero
universe u v
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {m : ℕ} {d : K.Carrierˣ}

namespace Identity

section Uniform
variable (m d)

/-- The connected parabolic system on the determinant-one subgroup of the full group. -/
def system : ClassicalParabolics K.Carrier (special m d) :=
  (parabolics K m d).changeGroup (specialEquiv K m d)

def realization : (system K m d).RationalRealization K.Carrier :=
  specialRealization (rationalParabolics K m d)

def comparison : (realization K m d).NormalizedComparison.{u,v} :=
  specialNormalizedComparison (rationalParabolics K m d)

/-- Erasing a redundant completion does not change the connected stabilizer. -/
theorem stable_stabilizer (s : StandardFlag m d) :
    (standardParabolic K (stableFlag s)).P = (standardParabolic K s).P := by
  unfold stableFlag
  split
  · rename_i h
    rcases s with ⟨c, _ | z⟩
    · rfl
    change c.last = m at h
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [SplitPlane.flag_top, SplitPlane.flag_top]
    have hl : m ∈ c.ends := by
      rcases c.ends.eq_empty_or_nonempty with he | hn
      · simp [EvenOrthogonal.Cuts.last, he, hm.ne] at h
      obtain ⟨k,hk,he⟩ := Finset.sup_mem_of_nonempty (f := id) hn
      exact (congrArg (fun j => j ∈ c.ends) ((show k = c.last from he).trans h)).mp hk
    rw [← Split.stabilizer_eq K hm z, ← Split.stabilizer_eq K hm z]
    congr 1
    ext i
    cases i with
    | inl i => rfl
    | inr b => exact ⟨fun _ => Or.inl hl, fun _ => Or.inl hl⟩
  · rfl

theorem mem_conjugate_iff (s : StandardFlag m d) (g x : special m d) :
    x ∈ conjugateSubgroup g (specialParabolic fullParabolicStatement s).P ↔
      specialEquiv K m d x ∈ conjugateSubgroup (specialEquiv K m d g) (standardParabolic K s).P := by
  rw [mem_conjugateSubgroup, mem_specialParabolic_P, stable_stabilizer,
    mem_conjugateSubgroup, map_mul, map_mul, map_inv]

theorem parabolic_iff (P : Subgroup (special m d)) :
    P ∈ (system K m d).parabolic ↔ ∃ (s : StandardFlag m d) (g : special m d),
      P = conjugateSubgroup g (specialParabolic fullParabolicStatement s).P := by
  let e := specialEquiv K m d
  change P.comap e.symm.toMonoidHom ∈ (parabolics K m d).parabolic ↔ _
  rw [EvenOrthogonal.MatrixModel.parabolic_iff]
  constructor
  · rintro ⟨s, y, h⟩
    obtain ⟨g, rfl⟩ := e.surjective y
    refine ⟨s, g, ?_⟩
    ext x
    rw [mem_conjugate_iff, ← h]
    change x ∈ P ↔ e.symm (e x) ∈ P
    rw [e.symm_apply_apply]
  · rintro ⟨s, g, rfl⟩
    refine ⟨s, e g, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Subgroup.mem_comap, show e.symm.toMonoidHom (e x) = x from e.symm_apply_apply x]
    exact mem_conjugate_iff K m d s g x

theorem flag_maximal_iff (s : StandardFlag m d) (g : special m d) :
    Maximal (fun Q => Q ∈ (system K m d).parabolic ∧ Q ≠ ⊤)
      (conjugateSubgroup g (specialParabolic fullParabolicStatement s).P) ↔ MaximalFlag s :=
  ((parabolics K m d).maximal_changeGroup_iff (specialEquiv K m d)
    (mem_conjugate_iff K m d s g)).trans
      (EvenOrthogonal.MatrixModel.flag_maximal_iff K m d s (specialEquiv K m d g))

theorem maximal_iff (P : Subgroup (special m d)) :
    Maximal (fun Q => Q ∈ (system K m d).parabolic ∧ Q ≠ ⊤) P ↔
      ∃ (s : StandardFlag m d) (g : special m d), MaximalFlag s ∧
        P = conjugateSubgroup g (specialParabolic fullParabolicStatement s).P := by
  constructor
  · intro h
    obtain ⟨s,g,rfl⟩ := (parabolic_iff K m d P).mp h.1.1
    exact ⟨s, g, (flag_maximal_iff K m d s g).mp h, rfl⟩
  · rintro ⟨s,g,hs,rfl⟩
    exact (flag_maximal_iff K m d s g).mpr hs
end Uniform

theorem stable_common (i : Fin m) : stableFlag (commonFlag d i) = commonFlag d i := by
  unfold stableFlag
  split <;> rfl

theorem stable_node (hm : 0 < m) (z : {w : K.Carrier // w ^ 2 = d.val}) (i : Split.Node m) :
    stableFlag (Split.nodeFlag z i) = Split.nodeFlag z i := by
  cases i with
  | inl i => exact stable_common K _
  | inr a =>
    have h : (terminalFlag m (Split.side z a)).cuts.last ≠ m := by
      simp [terminalFlag, EvenOrthogonal.Cuts.last, emptyCuts, hm.ne]
    exact ite_eq_right h

/-- The common or terminal Levi coordinates on an actual intersection with SO. -/
def flagLevi (s : StandardFlag m d) (hs : stableFlag s = s)
    (L : ClassicalLevi K.Carrier (standardParabolic K s).P) :
    ClassicalLevi K.Carrier (specialParabolic fullParabolicStatement s).P :=
  L.changeGroup (specialEquiv K m d) (fun x => by rw [mem_specialParabolic_P, hs])

theorem flagLevi_parts (s : StandardFlag m d) (hs : stableFlag s = s)
    (L : ClassicalLevi K.Carrier (standardParabolic K s).P)
    (hM : L.M = (standardParabolic K s).M) (hU : L.U = (standardParabolic K s).N) :
    (flagLevi K s hs L).M = (specialParabolic fullParabolicStatement s).M ∧
    (flagLevi K s hs L).U = (specialParabolic fullParabolicStatement s).N := by
  constructor
  · ext x
    change specialEquiv K m d x ∈ L.M ↔ _
    rw [hM, mem_specialParabolic_M, hs]
  · ext x
    change specialEquiv K m d x ∈ L.U ↔ _
    rw [hU, mem_specialParabolic_N, hs]

section Nonsplit
variable (d) (hd : ¬IsSquare d.val) (i : Fin m)

def commonData :
    (flagLevi K (commonFlag d i) (stable_common K i) (commonLevi K d i)).RationalData
      (specialRealization (Binary.rationalParabolics K m d hd)).toRationalRealization :=
  (Binary.commonData K m d hd i).changeGroup (specialEquiv K m d)
    (fun x => by rw [mem_specialParabolic_P, stable_common])

theorem common_parts :
    let L := flagLevi K (commonFlag d i) (stable_common K i) (commonLevi K d i)
    let P := specialParabolic fullParabolicStatement (commonFlag d i)
    L.M = P.M ∧ L.U = P.N := flagLevi_parts K _ _ (commonLevi K d i) rfl rfl

def commonComparison : (commonData K d hd i).Normalized.{u,v} :=
  (commonData K d hd i).normalized
end Nonsplit

section SplitCase
variable (hm : 0 < m) (z : {w : K.Carrier // w ^ 2 = d.val}) (i : Split.Node m)

def nodeData :
    (flagLevi K (Split.nodeFlag z i) (stable_node K hm z i) (Split.nodeLevi K z i)).RationalData
      (specialRealization (Split.rationalParabolics K hm z)).toRationalRealization :=
  (Split.nodeData K hm z i).changeGroup (specialEquiv K m d)
    (fun x => by rw [mem_specialParabolic_P, stable_node K hm z i])

theorem node_parts :
    let L := flagLevi K (Split.nodeFlag z i) (stable_node K hm z i) (Split.nodeLevi K z i)
    let P := specialParabolic fullParabolicStatement (Split.nodeFlag z i)
    L.M = P.M ∧ L.U = P.N := by
  apply flagLevi_parts <;> cases i <;> rfl

def nodeComparison : (nodeData K hm z i).Normalized.{u,v} :=
  (nodeData K hm z i).normalized
end SplitCase

end Identity
end Langlands.Endoscopy.ClassicalTits.Even
