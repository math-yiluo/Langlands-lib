import Langlands.Stabilization.Geometric.Descent.PureRestriction

/-! # Representatives compatible with a product of local component sets -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

section Representatives

variable {F : Type} [Field F] [CharZero F] {A : Component F} {I : Type}
  (R : Representatives A I)

theorem Representatives.separate {i j : I} (h : Frame.SameImage A (R.p i) (R.p j)) :
    i = j :=
  (R.enumerate _ (R.cocycle i)).unique (same_refl _) h

/-- Replacing every representative by a cohomologous cocycle in the cover preserves
the enumeration, provided that the new base representative is neutral. -/
def Representatives.replace (t : I → Cochain A) (h : t R.base = fun _ => 1)
    (ht : ∀ i, Frame.IsCocycle A (t i)) (he : ∀ i, Equivalent (t i) (R.p i)) :
    Representatives A I where
  base := R.base
  p := t
  neutral := h
  cocycle := ht
  enumerate q hq := by
    obtain ⟨i, hi, hu⟩ := R.enumerate q hq
    exact ⟨i, same_trans hi (he i).symm.same, fun j hj => hu j (same_trans hj (he j).same)⟩

end Representatives

variable {F : Type} [Field F] [NumberField F] {A : Component F} {J : Place F → Type}
    (c : ∀ v : Place F, ClosureMap F (AtPlace F v))

abbrev At (A : Component F) (v : Place F) := baseComponent A (AtPlace F v)

/-- Global and local enumerations, with one global cocycle selected for
each local representative and a change in the cover for each other lift. -/
structure TupleSystem (A : Component F) (c : ∀ v : Place F, ClosureMap F (AtPlace F v))
    (J : Place F → Type) where
  globalReps : Representatives A (∀ v, J v)
  localReps : ∀ v, Representatives (At A v) (J v)
  sectionIndex : ∀ v, J v → ∀ w, J w
  atBase : ∀ v, sectionIndex v (localReps v).base = globalReps.base
  baseAt : ∀ v, globalReps.base v = (localReps v).base
  restricts : ∀ v j, Matches (c v) (globalReps.p (sectionIndex v j)) ((localReps v).p j)
  related : ∀ v i, Related (c v) (globalReps.p i) (globalReps.p (sectionIndex v (i v)))

theorem finite_tuples [∀ v, Finite (J v)] (hf : ∀ v, Subsingleton (J (.inr v))) :
    Finite (∀ v, J v) := by
  refine Finite.of_injective (fun i w => i (Sum.inl w) :
    (∀ v, J v) → ∀ w : NumberField.InfinitePlace F, J (.inl w)) ?_
  intro i j h
  funext v
  cases v with
  | inl w => exact congrFun h w
  | inr v => exact (hf v).elim _ _

namespace TupleSystem

variable (S : ∀ v, Representatives (At A v) (J v))

private theorem exists_globalReps (hd : DerivedImageRealPlacesStatement)
    (hA : IsDerivedSubgroup (A.π ≫ A.d))
    (hl : ∀ i : ∀ v, J v, ∃ p : Cochain A, Frame.IsCocycle A p ∧
      ∀ v, Equivalent (restriction (c v) p) ((S v).p (i v))) :
    ∃ R : Representatives A (∀ v, J v), R.base = (fun v => (S v).base) ∧
      ∀ i v, Equivalent (restriction (c v) (R.p i)) ((S v).p (i v)) := by
  classical
  let b := fun v => (S v).base
  have h : ∀ i : ∀ v, J v, ∃ p : Cochain A, Frame.IsCocycle A p ∧
      (∀ v, Equivalent (restriction (c v) p) ((S v).p (i v))) ∧ (i = b → p = fun _ => 1) := by
    intro i
    by_cases hi : i = b
    · subst i
      refine ⟨_, neutral_cocycle A, fun v => ?_, fun _ => rfl⟩
      rw [restriction_neutral, show b v = (S v).base from rfl, (S v).neutral]
      exact equivalent_refl _
    · obtain ⟨p, hp, he⟩ := hl i
      exact ⟨p, hp, he, fun h => (hi h).elim⟩
  choose p hp he hn using h
  refine ⟨⟨b, p, hn b rfl, hp, ?_⟩, rfl, he⟩
  intro q hq
  choose i hi using fun v => ((S v).enumerate _ (restriction_cocycle (c v) hq)).exists
  refine ⟨i, same_of_real c hd hA hq (hp i) (fun w _ =>
    same_trans (hi (.inl w)) (he i (.inl w)).symm.same), ?_⟩
  intro j hj
  funext v
  exact ((S v).enumerate _ (restriction_cocycle (c v) hq)).unique
    (same_trans (same_restriction (c v) hj) (he j v).same) (hi v)

/-- Lift all tuples in simply connected cohomology, then normalize each local
representative using the tuple supported at its own place. -/
theorem nonempty (hd : DerivedImageRealPlacesStatement) (hA : IsDerivedSubgroup (A.π ≫ A.d))
    (hl : ∀ i : ∀ v, J v, ∃ p : Cochain A, Frame.IsCocycle A p ∧
      ∀ v, Equivalent (restriction (c v) p) ((S v).p (i v))) :
    Nonempty (TupleSystem A c J) := by
  classical
  obtain ⟨R, hb, he⟩ := exists_globalReps c S hd hA hl
  let s := fun v j => Function.update R.base v j
  have hs (v : Place F) : s v (S v).base = R.base := by
    unfold s
    rw [hb, Function.update_eq_self]
  let t := fun v j => restriction (c v) (R.p (s v j))
  have ht (v : Place F) (j : J v) : Equivalent (t v j) ((S v).p j) := by
    have h := he (s v j) v
    rw [show s v j v = j from Function.update_self _ _ _] at h
    exact h
  have hn (v : Place F) : t v (S v).base = fun _ => 1 := by
    unfold t
    rw [hs, R.neutral, restriction_neutral]
  let S' := fun v => (S v).replace (t v) (hn v)
    (fun j => restriction_cocycle (c v) (R.cocycle (s v j))) (ht v)
  refine ⟨⟨R, S', s, hs, fun v => congrFun hb v,
    fun v j => restriction_matches _ _, fun v i => ?_⟩⟩
  exact (related_iff (c v)).mpr ((he i v).trans (ht v (i v)).symm)

theorem finite_section (T : TupleSystem A c J) (v : FinitePlace F)
    (h : Subsingleton (J (.inr v))) (j : J (.inr v)) :
    T.sectionIndex (.inr v) j = T.globalReps.base := by
  rw [h.elim j (T.localReps (.inr v)).base, T.atBase]

end TupleSystem
end Langlands.Stabilization.Geometric.Descent.PureFamily
