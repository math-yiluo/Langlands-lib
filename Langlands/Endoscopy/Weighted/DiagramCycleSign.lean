import Langlands.Endoscopy.Weighted.DiagramCycleLines

/-! # The sign of the first return on a pinned root line -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramRootCycle
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo.Local Nonstandard Function
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 10000

section
variable {D : BasedDatum.{0,0,0}} (C : DiagramRootCycle D)

theorem perm_opposite (a : D.I) : C.perm (D.datum.reflectionPerm a a) =
    D.datum.reflectionPerm (C.perm a) (C.perm a) := by
  apply D.datum.root.injective
  have he (b) : C.θ.weightEquiv (D.datum.root b) = D.datum.root (C.perm b) :=
    C.θ.toHom.root_weightMap_apply _ _ b
  rw [← he,D.datum.root_reflectionPerm,D.datum.reflection_apply_self,map_neg,he,
    D.datum.root_reflectionPerm,D.datum.reflection_apply_self]

theorem exchanged_of_opposite {a : D.I} (h : C.Exchanged (D.datum.reflectionPerm a a)) :
    C.Exchanged a := by
  obtain ⟨b,hb⟩ := h
  refine ⟨D.datum.reflectionPerm b b,?_⟩
  rw [D.datum.root_reflectionPerm,D.datum.reflection_apply_self] at hb
  rw [C.perm_opposite,D.datum.root_reflectionPerm,D.datum.reflection_apply_self,
    D.datum.root_reflectionPerm,D.datum.reflection_apply_self,← neg_add,← hb,neg_neg]

theorem twice_of_sum {i a : D.I} (hi : C.perm i = i)
    (ha : D.datum.root i = D.datum.root a + D.datum.root (C.perm a)) :
    (C.power 2).perm a = a := by
  have hh := C.power_sum ha 1
  rw [pow_one,hi,ha,add_comm (D.datum.root a)] at hh
  rw [C.power_perm,sq,Equiv.Perm.mul_apply]
  exact D.datum.root.injective (add_left_cancel hh).symm

end

variable {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

/-- A Lie endomorphism acting by the based permutation on root lines and
preserving the prescribed vectors at simple roots. -/
structure PinnedAction (p : SplitPinning G) (C : DiagramRootCycle (datumOfPinning p)) where
  act : Module.End K (Additive (lieKernel G K))
  bracket : ∀ v w, act ⁅v,w⁆ = ⁅act v,act w⁆
  lines : ∀ a v, v ∈ line p a → act v ∈ line p (C.perm a)
  pinned : ∀ a ∈ p.base.support, act (vector p a) = vector p (C.perm a)

namespace PinnedAction
variable {C : DiagramRootCycle (datumOfPinning p)} (P : PinnedAction p C)

/-- Powers retain the pinning for the corresponding iterated permutation. -/
def power (n : ℕ) : PinnedAction p (C.power n) where
  act := P.act ^ n
  bracket v w := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => simp only [pow_succ',Module.End.mul_apply,ih,P.bracket]
  lines a v hv := by
    rw [C.power_perm]
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact hv
    | succ n ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Equiv.Perm.mul_apply]
      exact P.lines _ _ ih
  pinned a ha := by
    induction n with
    | zero => rw [C.power_perm,pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,P.pinned ((C.power n).perm a) (((C.power n).based a).mp ha),
        C.power_perm,C.power_perm,pow_succ',Equiv.Perm.mul_apply]

variable [LocallyOfFiniteType G.X.hom] [CharZero K] {i : p.rootIndex}

theorem fixed_positive (hi : C.perm i = i) (hp : p.base.IsPos i)
    (hn : ¬ C.Exchanged i) : P.act (vector p i) = vector p i := by
  obtain ⟨v,hv,he⟩ := (raising p).fixed_vector P.act P.bracket (C := C) P.pinned hi hp hn
  obtain ⟨t,ht⟩ := multiple p i hv (vector_line p i).1
  rw [ht,map_smul,he]

theorem fixed_opposite (hi : C.perm i = i) (he : P.act (vector p i) = vector p i) :
    P.act (vector p (p.rootDatum.reflectionPerm i i)) = vector p (p.rootDatum.reflectionPerm i i) := by
  let j := p.rootDatum.reflectionPerm i i
  have hj : C.perm j = j := by
    exact (C.perm_opposite i).trans (by rw [hi])
  have hw := P.lines j _ (vector_line p j)
  rw [hj] at hw
  obtain ⟨t,ht⟩ := multiple p j (vector_line p j) hw.1
  obtain ⟨d,hd,hb⟩ := opposite_test p i
  change ⁅⁅vector p i,vector p j⁆,vector p i⁆ = d • vector p i at hb
  have hh := congrArg P.act hb
  rw [P.bracket,P.bracket,he,ht,lie_smul,smul_lie,hb,map_smul,he] at hh
  have ht' : t = 1 := smul_left_injective K (smul_ne_zero hd (vector_line p i).2)
    (hh.trans (one_smul K _).symm)
  exact ht.trans (by rw [ht',one_smul])

theorem fixed_of_not_exchanged (hi : C.perm i = i) (hn : ¬ C.Exchanged i) :
    P.act (vector p i) = vector p i := by
  rcases RootPairing.Base.IsPos.or_neg p.base i with hp | hp
  · exact P.fixed_positive hi hp hn
  · have hj : C.perm (p.rootDatum.reflectionPerm i i) = p.rootDatum.reflectionPerm i i :=
      (C.perm_opposite i).trans (by rw [hi])
    have e := P.fixed_opposite hj (P.fixed_positive hj hp (fun h => hn (C.exchanged_of_opposite h)))
    have he (a : p.rootIndex) : p.rootDatum.root (p.rootDatum.reflectionPerm a a) =
        -p.rootDatum.root a := by rw [p.rootDatum.root_reflectionPerm,p.rootDatum.reflection_apply_self]
    have hh : p.rootDatum.reflectionPerm (p.rootDatum.reflectionPerm i i)
        (p.rootDatum.reflectionPerm i i) = i := p.rootDatum.root.injective (by rw [he,he,neg_neg])
    rwa [hh] at e

theorem neg_of_exchanged (hi : C.perm i = i) (h : C.Exchanged i) :
    P.act (vector p i) = -vector p i := by
  obtain ⟨a,ha⟩ := h
  have he := C.twice_of_sum hi ha
  have hn : ¬ (C.power 2).Exchanged a := fun h =>
    C.not_double_of_sum (by simp; exact .rfl) ha (C.double_of_exchanged h)
  have hf := (P.power 2).fixed_of_not_exchanged he hn
  change (P.act ^ 2) (vector p a) = vector p a at hf
  rw [sq,Module.End.mul_apply] at hf
  have hw := bracket_vector p (a := a) (b := C.perm a) (c := i) ha (P.lines a _ (vector_line p a))
  obtain ⟨t,ht⟩ := multiple p i hw (vector_line p i).1
  rw [ht,map_smul,P.bracket,hf,← lie_skew,smul_neg]

theorem first_return (i : p.rootIndex) {v : Additive (lieKernel G K)}
    (hv : v ∈ weightSpace p.inclusion (p.rootDatum.root i)) :
    (P.act ^ minimalPeriod C.perm i) v = (if C.Double i then (-1 : K) else 1) • v := by
  let n := minimalPeriod C.perm i
  have hi : (C.power n).perm i = i := by
    rw [C.power_perm]
    exact isPeriodicPt_minimalPeriod C.perm i
  obtain ⟨t,ht⟩ := multiple p i (vector_line p i) hv
  change (P.power n).act v = _
  rw [ht,map_smul,C.double_iff]
  split
  · rename_i h
    rw [(P.power n).neg_of_exchanged hi h,smul_neg,neg_one_smul]
  · rename_i h
    rw [(P.power n).fixed_of_not_exchanged hi h,one_smul]

end PinnedAction
end Langlands.Endoscopy.Weighted.DiagramRootCycle
