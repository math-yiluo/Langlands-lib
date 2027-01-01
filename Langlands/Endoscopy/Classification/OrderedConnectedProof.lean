import Langlands.Endoscopy.Classification.OrderedConnected

/-! # The rational character expansion on the connected packet group -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open _root_.CategoryTheory HarmonicAnalysis MeasureTheory SmoothRep Aubert.General
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o

namespace LocalGroup
variable {L R : LocalGroup.{g}} {H : OpenSubgroup L.X}

private def full (hH : ∀ x, x ∈ H) : H.toSubgroup ≃ₜ* L.X where
  toFun := Subtype.val
  invFun := fun x => ⟨x, hH x⟩
  map_mul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private theorem full_measure (hH : ∀ x, x ∈ H) :
    MeasurePreserving (full hH) (Cut.measure L H) L.haar := by
  have hj : MeasurableEmbedding H.toSubgroup.subtype :=
    H.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hs : Function.Surjective H.toSubgroup.subtype := (full hH).surjective
  refine ⟨hj.measurable, ?_⟩
  change (L.haar.comap H.toSubgroup.subtype).map H.toSubgroup.subtype = L.haar
  rw [hj.map_comap, hs.range_eq, Measure.restrict_univ]

private theorem compare_model (E : Change L R) (hH : ∀ y, y ∈ H) (π : L.Irr.{g,r}) :
    Nonempty (pullback ((full hH).trans E.e) (R.model (E.label π)) ≅ Cut.model L H π) := by
  obtain ⟨i⟩ := E.model_label π
  let a := (pullbackFunctor E.e).mapIso i ≪≫ pullbackSymmIso E.e.symm (L.model π)
  exact ⟨(pullbackFunctor (full hH)).mapIso a⟩

/-- First transport the Jacquet module and its induction, then compare characters
on the two tests corresponding under the same group equivalence. -/
private theorem compare_term [NonarchimedeanGroup R.X]
    (E : Change L R) (hH : ∀ y, y ∈ H) (C : Cut L H) {P M U : Subgroup R.X}
    (h : IsSemidirectDecomposition P M U) (hc : IsClosed (U : Set R.X))
    (hP : ∀ x : H.toSubgroup, x ∈ C.P ↔ E.e x.val ∈ P)
    (hM : ∀ x : H.toSubgroup, x ∈ C.M ↔ E.e x.val ∈ M)
    (hU : ∀ x : H.toSubgroup, x ∈ C.U ↔ E.e x.val ∈ U)
    (π : L.Irr.{g,max (g+1) r})
    (ha : IsAdmissible ((inductionJacquetFunctor.{g,max (g+1) r} h hc).obj
      (R.model (E.label π))).representation)
    (hb : IsAdmissible (C.induce (C.jacquet π)).representation) (f : SchwartzBruhat L.X) :
    Character.distribution R.haar _ ha (E.test f) =
      C.inducedTrace (C.jacquet π) hb f := by
  let := C.na
  let := C.lc
  let j := (full hH).trans E.e
  have hj : MeasurePreserving j (Cut.measure L H) R.haar := E.measure.comp (full_measure hH)
  have hf : Hecke.TestFunction.pullback j.symm.toHomeomorph (Cut.test L H f) = E.test f := by
    ext x
    rfl
  let A := R.model (E.label π)
  let V := (inductionJacquetFunctor.{g,max (g+1) r} h hc).obj A
  obtain ⟨a⟩ := compare_model E hH π
  let b := GroupTransport.jacquetIsoApp h C.decomp j hM hU hc C.closedU A ≪≫
    (jacquetFunctor C.decomp C.closedU).mapIso a
  let d : pullback j V ≅ C.induce (C.jacquet π) :=
    GroupTransport.inductionIsoApp h C.decomp j hP hM hU hc C.closedU
      ((jacquetFunctor h hc).obj A) ≪≫
      (normalizedInductionFunctor C.decomp C.closedU).mapIso b
  have hv := isAdmissible_comp_continuousMulEquiv V.representation j ha
  rw [← hf]
  exact (JacquetLanglands.distribution_comp_continuousMulEquiv R.haar (Cut.measure L H) j hj
    V.representation ha hv (Cut.test L H f)).symm.trans
      (LinearMap.congr_fun (Character.distribution_eq_of_equiv (Cut.measure L H) hv hb
        (equivOfIso d)) (Cut.test L H f))

set_option maxHeartbeats 450000 in
private theorem compare_reindexed [NonarchimedeanGroup R.X]
    (E : Change L R) (hH : ∀ y, y ∈ H) {P : Type} [Fintype P]
    (C : Cuts.{g,max (g+1) r} L H P) {I₀ : Type g} [Fintype I₀] [LinearOrder I₀]
    (S : ConnectedSystem.{g,g,max (g+1) r} R I₀) (t : P ≃ Finset I₀)
    (d : Finset I₀ → ℕ)
    (ht : ∀ p, C.rank p = d (t p) ∧
      (∀ x : H.toSubgroup, x ∈ (C.cut p).P ↔ E.e x.val ∈ S.P (t p)) ∧
      (∀ x : H.toSubgroup, x ∈ (C.cut p).M ↔ E.e x.val ∈ S.M (t p)) ∧
      (∀ x : H.toSubgroup, x ∈ (C.cut p).U ↔ E.e x.val ∈ S.U (t p)))
    (π : L.Irr.{g,max (g+1) r}) :
    (∑ I : Finset I₀, (-1 : ℤ) ^ d I • Character.distribution R.haar
      (S.term (E.label π) I).representation (S.adm _ (S.term_length (E.label π) I))).comp
        E.test.toLinearMap = C.alternating π := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply, Cuts.alternating, LinearMap.sum_apply, LinearMap.sum_apply]
  symm
  refine Fintype.sum_equiv t _ _ fun p => ?_
  obtain ⟨hr, hP, hM, hU⟩ := ht p
  simp only [LinearMap.smul_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    smul_eq_mul, hr]
  exact congrArg (_ * ·) (compare_term.{g,r} E hH (C.cut p) (S.h (t p)) (S.closed (t p))
    hP hM hU π (S.adm _ (S.term_length (E.label π) (t p))) (C.induced p π) f).symm

open Aubert.General.RationalPointFamily
set_option maxHeartbeats 500000 in
private theorem compare_alternating {k : Type g} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (D : RationalChart k) (e : D.X ≃ₜ* L.X)
    (hc : ∀ x, x ∈ L.identity) (hH : ∀ y, y ∈ H) {P : Type} [Fintype P]
    (C : Cuts.{g,max (g+1) r} L H P) (hs : D.StandardCuts e C) (π : L.Irr.{g,max (g+1) r}) :
    (D.atGroup.{g,r,g} e hc).inner π = C.alternating π := by
  obtain ⟨t, ht⟩ := hs
  let E := D.change e hc
  let S := D.system.{g,r} (D.pointMeasure e)
  let d := fun I : Finset D.Roots => GroupScheme.rationalCharacterRank
    (GroupScheme.Standard.leviScheme D.i D.ν (rootSet D.i D.ν I))
  exact (congrArg (fun l : Distribution (D.group (D.pointMeasure e)).X =>
    l.comp E.test.toLinearMap) (D.inner_eq.{g,r} (D.pointMeasure e) (E.label π))).trans
      (compare_reindexed.{g,r} E hH C S t d ht π)

end LocalGroup

/-- Standard cuts realize the rational inner distribution on all tests and give
the induction formula at every connected packet key. -/
theorem orderedConnected : OrderedConnectedStatement.{u,v,w,i,g,r,o} := by
  intro k _ _ _ _
  constructor
  · intro D L e hc H hH P _ C hs π
    exact LocalGroup.compare_alternating D e hc hH C hs π
  · intro W _ _ K B T x s h P _ C hs π f _
    have hc := B.Y.connected (B.P x).group h
    have hH : ∀ y, y ∈ B.acting x s := by
      intro y
      rw [PacketTable.acting, ite_eq_right (fun hh => h hh.1)]
      exact hc _
    rw [ite_eq_right (fun hh => h hh.1), PacketTable.Operators.models, dite_eq_right h]
    exact LinearMap.congr_fun (LocalGroup.compare_alternating _ _ hc hH C hs π) f

end Langlands.Endoscopy.Classification
