import Langlands.Stabilization.Geometric.Descent.ProperTorus

/-! # Bounded lifts from the projected expansions of the proper rows -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {I : Set (EllipticCase.{0,0,0,0} F)}

section

variable {S : Finset (Place F)} {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.ΔE} {B : StableBase A e} {C : CoefficientFamilies.{0,0,0,0} A}
    {Y : StableSum W C B} {R : QuotientChoices Q}

/-- One separating test suffices to recover lifts of *all* the classes
with nonzero indicator, even those with zero coefficient. -/
theorem StableSum.NoncentralData.bounded (D : Y.NoncentralData I R)
    (ha : A.admissibleΔE e) (hn : ¬ CentralΔE q A e)
    (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0) :
    ∃ y, q.BoundedLift S B.i (Y.rep d).image y := by
  obtain ⟨g, hg, hs⟩ := D.reduction.isolate_projected_away W D.variation ha hn _
    D.expansion.rows.discrete
  obtain ⟨_, _, _, _, L, _⟩ := D.expansion.rows.group g ⟨hg, by rwa [← D.expansion.same]⟩
  exact ⟨_, L.lift d hd⟩

end

namespace ProperRow

variable {A : CoefficientCase.{0,0,0,0} F} {a : A.D.Γ} {ha : A ∈ W.cases}

/-- Keep only the auxiliary datum and its chosen covering map, forgetting
all tests, characters, levels and unipotent labels. -/
structure Cover (A : CoefficientCase.{0,0,0,0} F) where
  e : A.C.proper.reps.Index
  H : GlobalKGroup F
  r : GlobalCentralExtension H (A.C.proper.aux e).base
  sc : H.toMultipleGroup.SimplyConnectedDerived

def Model.cover {x : ↥(properRows A a)} (P : Model ha x) : Cover A :=
  ⟨x.val.val.1.1, P.H, P.r, P.Z.simplyConnected⟩

variable (X : ∀ x : ↥(properRows A a), Model ha x)

/-- Tag a rational section by the actual datum and component of its image. -/
def Cover.image (p : Cover A) (i : p.H.Index) (y : (p.H.component i).points) : PointSpace A :=
  ⟨p.e, p.r.index i, rationalPoints.map (p.r.map i) y⟩

set_option maxHeartbeats 800000 in
theorem lift_point (hr : ∀ x, (X x).Reduction I) (t : Lift X)
    (hn : ¬ CentralSection (point X t).2.2) :
    let p := (X t.1).cover
    ∃ i : p.H.Index, (∃ K : Levels (p.H.component i).G, HyperspecialOutside A.V K) ∧
      ∃ y : (p.H.component i).points, BoundedOutside A.V y ∧ p.image i y = point X t := by
  let P := X t.1
  have h : ¬ CentralΔE (aux t.1).extension P.D P.e := mt (P.Y.rep t.2.val).central_iff.mpr hn
  obtain ⟨_, L, ⟨N⟩, _⟩ := (hr t.1).other h
  obtain ⟨u, hu⟩ := L.outer.surjective t.2.val
  have hi : (L.upper.rep u).indicator ≠ 0 := by
    change (L.rep u).indicator ≠ 0
    rw [L.indicator, hu]
    exact t.2.property
  obtain ⟨y, hy, hb⟩ := N.bounded (P.transport.admissible_extended P.Z.weyl _ P.admissible)
    (mt (P.Z.labels.central_extended P.e) h) u hi
  refine ⟨L.base.i, ⟨N.level, N.good⟩, y, (P.H.boundedOutside_iff _).mp hb, ?_⟩
  have he : (L.upper.rep u).sectionAt = (P.Y.rep t.2.val).sectionAt := by
    have ht : (L.upper.rep u).sectionAt = (P.Y.rep (L.outer u)).sectionAt :=
      StableBase.liftRepresentative_section L.same u _
    rwa [hu] at ht
  unfold Cover.image
  change (⟨_, _, rationalPoints.map (P.r.map L.base.i) y⟩ : PointSpace A) = _
  rw [hy]
  exact congrArg (fun s => (⟨t.1.val.val.1.1, s⟩ : PointSpace A)) he

def sectionKey (s : PointSpace A) : ClassSpace A :=
  ⟨s.1, s.2.1, {z | StableConjugate ((A.C.proper.aux s.1).base.component s.2.1).reductive s.2.2 z}⟩

theorem point_key (t : Lift X) : sectionKey (point X t) = key X t :=
  congrArg (fun c => (⟨t.1.val.val.1.1, (aux t.1).extension.index (X t.1).B.i, c⟩ : ClassSpace A))
    ((X t.1).globalClass_spec t.2).2.2.symm

def Cover.points (p : Cover A) (i : p.H.Index) : Set (PointSpace A) :=
  {s | s ∈ Set.range (point X) ∧ (∃ K : Levels (p.H.component i).G, HyperspecialOutside A.V K) ∧
    ∃ y : (p.H.component i).points, BoundedOutside A.V y ∧ p.image i y = s}

namespace TorusComparison

variable {X} (J : TorusComparison X)

include J in
theorem finite_central : {s ∈ Set.range (point X) | CentralSection s.2.2}.Finite := by
  have := A.C.proper.reps.finite
  have : ∀ e, Finite (A.C.proper.aux e).base.Index := fun e => (A.C.proper.aux e).base.finite
  let T (e : A.C.proper.reps.Index) (j : (A.C.proper.aux e).base.Index) :=
    {s ∈ sections X e j | CentralSection s}
  have hf (e j) : (T e j).Finite := by
    apply Set.Finite.of_finite_image (f := localClass (A.C.proper.aux e).base j J.place.val)
    · apply ((J.torus e j).finite_classes _).subset
      exact (Set.image_mono (show T e j ⊆ sections X e j from fun _ h => h.1)).trans
        (J.local_image e j)
    intro s hs t _ he
    exact hs.2.eq_of_geometric ((A.C.proper.aux e).base.component j).reductive
      (geometric_conjugacy_of_local (((A.C.proper.aux e).base.localization J.place.val).component j)
        (ConjClasses.mk_eq_mk_iff_isConj.mp he))
  refine (Set.finite_iUnion fun e => Set.finite_iUnion fun j =>
    (hf e j).image (fun s => (⟨e, j, s⟩ : PointSpace A))).subset ?_
  rintro ⟨e, j, s⟩ hs
  exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨j, s, hs, rfl⟩⟩

include J in
theorem finite_cover (p : Cover A) (i : p.H.Index) :
    (sectionKey '' p.points X i).Finite := by
  classical
  by_cases hk : ∃ K : Levels (p.H.component i).G, HyperspecialOutside A.V K
  · obtain ⟨K, hK⟩ := hk
    let Q := (A.C.proper.aux p.e).base
    let j := p.r.index i
    let T : Set (Q.component j).points := {s | (⟨p.e, j, s⟩ : PointSpace A) ∈ p.points X i}
    have ht : T ⊆ sections X p.e j := fun _ h => h.1
    have hb : Nonempty (BoundedCover (Q.component j) T) := by
      refine ⟨⟨⟨_, _, _, _, p.r.toCentralExtension.componentZExtension p.sc i⟩, A.V, A.T.arch,
        K, hK, ?_⟩⟩
      intro s hs
      obtain ⟨y, hy, he⟩ := hs.2.2
      have he' : rationalPoints.map (p.r.map i) y = s :=
        eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj he).2)).2
      have hss := (sections_spec X p.e j (ht hs)).1
      rw [← he'] at hss
      exact ⟨y, ((p.H.component i).semisimple_iff y).mp
        ((p.r.toCentralExtension.semisimple_map_iff i y).mp hss), hy, he'⟩
    have hf := finite_stable_image Q j J.place.val hb.some
      (((J.torus p.e j).finite_classes _).subset ((Set.image_mono ht).trans (J.local_image p.e j)))
    refine (hf.image (fun c => (⟨p.e, j, c⟩ : ClassSpace A))).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨y, _, rfl⟩ := hs.2.2
    exact ⟨_, Set.mem_range_self (⟨_, hs⟩ : T), rfl⟩
  · have he : p.points X i = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hk h.2.1
    rw [he, Set.image_empty]
    exact Set.finite_empty

include J in
/-- Finite choice of auxiliary extensions suffices. The levels in the
separating test expansions may vary with the row. -/
theorem finite_of_reduction (hr : ∀ x, (X x).Reduction I)
    (hc : (Set.range fun x => (X x).cover).Finite) : (Set.range (key X)).Finite := by
  have : Finite (Set.range fun x => (X x).cover) := hc
  have : ∀ p : Set.range fun x => (X x).cover, Finite p.val.H.Index := fun p => p.val.H.finite
  refine ((J.finite_central.image sectionKey).union (Set.finite_iUnion fun p : Set.range
    (fun x => (X x).cover) => Set.finite_iUnion (J.finite_cover p.val))).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [← point_key]
  by_cases h : CentralSection (point X t).2.2
  · exact Or.inl ⟨_, ⟨Set.mem_range_self _, h⟩, rfl⟩
  obtain ⟨i, hk, hy⟩ := lift_point X hr t h
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨_, Set.mem_range_self t.1⟩,
    Set.mem_iUnion.mpr ⟨i, _, ⟨Set.mem_range_self _, hk, hy⟩, rfl⟩⟩)

include J in
/-- The proper sum over occurring classes, with finiteness deduced from
the local torus comparison and the reductions used in the descent. -/
theorem expansion {i : A.G.Index} (b : Choice F (A.G.component i).G) (L : Matches X)
    (hs : StableReductionStatement) (ht : InvariantLeviTransportStatement)
    (hdim : DescendantDimensionStatement.{0}) (ih : InductionHypothesis A.G I)
    (h : ∀ x, (X x).Normalized b) (hr : ∀ x, (X x).Reduction I)
    (hc : (Set.range fun x => (X x).cover).Finite) (ho : Covers L) :
    properCoordinate A.C a = classSum b X :=
  grouped b L (J.finite_of_reduction hr hc) hs ht hdim ih h hr ho

end TorusComparison
end ProperRow
end Langlands.Stabilization.Geometric.Descent
