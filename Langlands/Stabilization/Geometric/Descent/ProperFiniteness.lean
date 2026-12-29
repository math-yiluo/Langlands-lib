import Langlands.Stabilization.Geometric.Descent.InducedUnits
import Langlands.Stabilization.Geometric.Descent.ProperGrouping

/-! # A local finiteness test for the global indices of the proper expansion -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.ProperRow

open TwistedElliptic (Geom geometricPoint)

variable {F : Type} [Field F] [NumberField F]

/-- A z-extension with a common set of places for lifting a family of sections.
The set of places used to bound the lifts may be enlarged. -/
structure BoundedCover (C : Component F) (T : Set C.points) where
  ext : ZExtension C.G
  S : Finset (Place F)
  arch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S
  K : Levels ext.H
  hyperspecial : HyperspecialOutside S K
  lifts : ∀ t ∈ T, ∃ y : rationalPoints ext.H, SemisimplePoint.IsSemisimple y ∧
    BoundedOutside S y ∧ rationalPoints.map ext.p y = t

variable (Q : GlobalKGroup F) (i : Q.Index) (v : Place F)

abbrev LocalClass := ConjClasses (Geom ((Q.localGroup v).component ((Q.localization v).index i)).G)

def localClass (s : (Q.component i).points) : LocalClass Q i v :=
  ConjClasses.mk (geometricPoint (((Q.localization v).component i).onPoints s))

theorem finite_stable_image {T : Set (Q.component i).points} (B : BoundedCover (Q.component i) T)
    (hl : (localClass Q i v '' T).Finite) :
    (Set.range fun t : T => {s | StableConjugate (Q.component i).reductive t.val s}).Finite := by
  apply (CentralQuotient.ofZExtension B.ext.isZExtension).finite_stableClasses B.arch B.hyperspecial
    B.ext.isZExtension.derived_simplyConnected _ B.lifts
  let g (t : T) := ConjClasses.mk (geometricPoint t.val)
  choose r hr using (fun d : Set.range g => d.property)
  let f (d : Set.range g) := localClass Q i v (r d).val
  have hf : Function.Injective f := by
    intro b c he
    apply Subtype.ext
    rw [← hr b, ← hr c]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr
      (geometric_conjugacy_of_local ((Q.localization v).component i)
        (ConjClasses.mk_eq_mk_iff_isConj.mp he))
  exact Set.finite_coe_iff.mp ((Set.finite_range_iff hf).mp
    (hl.subset (by rintro _ ⟨c, rfl⟩; exact ⟨_, (r c).property, rfl⟩)))

variable {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F}
    {a : A.D.Γ} {ha : A ∈ W.cases} (X : ∀ x : ↥(properRows A a), Model ha x)

abbrev PointSpace (A : CoefficientCase.{0,0,0,0} F) :=
  Σ e : A.C.proper.reps.Index, Σ j : (A.C.proper.aux e).base.Index,
    ((A.C.proper.aux e).base.component j).points

/-- The point giving the class of one occurrence in the expansion. -/
def point (t : Lift X) : PointSpace A :=
  ⟨t.1.val.val.1.1, (aux t.1).extension.index (X t.1).B.i, ((X t.1).Y.rep t.2.val).image⟩

variable (e : A.C.proper.reps.Index) (j : (A.C.proper.aux e).base.Index)

/-- Retain all contributing lifts over this datum and component, including
those from rows whose sum happens to vanish. -/
def sections : Set ((A.C.proper.aux e).base.component j).points :=
  {s | (⟨e, j, s⟩ : PointSpace A) ∈ Set.range (point X)}

theorem sections_spec {s : ((A.C.proper.aux e).base.component j).points}
    (hs : s ∈ sections X e j) :
    ((A.C.proper.aux e).base.component j).Semisimple s ∧
    IsElliptic ((A.C.proper.aux e).base.component j).reductive s ∧ BoundedOutside A.V s := by
  obtain ⟨t, ht⟩ := hs
  let P (p : PointSpace A) := ((A.C.proper.aux p.1).base.component p.2.1).Semisimple p.2.2 ∧
    IsElliptic ((A.C.proper.aux p.1).base.component p.2.1).reductive p.2.2 ∧ BoundedOutside A.V p.2.2
  change P ⟨e, j, s⟩
  rw [← ht]
  have h := (X t.1).globalClass_spec t.2
  exact ⟨((X t.1).Y.rep t.2.val).matchesAt.1, h.1, h.2.1⟩

/-- It suffices to control one local geometric image per datum and component. -/
theorem finite_key (B : ∀ e j, BoundedCover ((A.C.proper.aux e).base.component j) (sections X e j))
    (hl : ∀ e j, ∃ v, (localClass (A.C.proper.aux e).base j v '' sections X e j).Finite) :
    (Set.range (key X)).Finite := by
  let C (e : A.C.proper.reps.Index) (j : (A.C.proper.aux e).base.Index) (s : sections X e j) :
      ClassSpace A := ⟨e, j, {b | StableConjugate ((A.C.proper.aux e).base.component j).reductive s.val b}⟩
  have hc (e : A.C.proper.reps.Index) (j : (A.C.proper.aux e).base.Index) :
      (Set.range (C e j)).Finite := by
    obtain ⟨v, hv⟩ := hl e j
    have h := finite_stable_image (A.C.proper.aux e).base j v (B e j) hv
    exact (h.image (fun d => (⟨e, j, d⟩ : ClassSpace A))).subset (by
      rintro _ ⟨s, rfl⟩
      exact ⟨_, Set.mem_range_self s, rfl⟩)
  have := A.C.proper.reps.finite
  have : ∀ e, Finite (A.C.proper.aux e).base.Index := fun e => (A.C.proper.aux e).base.finite
  refine (Set.finite_iUnion fun e => Set.finite_iUnion (hc e)).subset ?_
  rintro _ ⟨t, rfl⟩
  refine Set.mem_iUnion.mpr ⟨(point X t).1, Set.mem_iUnion.mpr ⟨(point X t).2.1, ?_⟩⟩
  refine ⟨⟨(point X t).2.2, t, rfl⟩, ?_⟩
  exact congrArg (fun c => (⟨t.1.val.val.1.1, (aux t.1).extension.index (X t.1).B.i, c⟩ : ClassSpace A))
    ((X t.1).globalClass_spec t.2).2.2.symm

end Langlands.Stabilization.Geometric.Descent.ProperRow
