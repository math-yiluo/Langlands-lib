import Langlands.Ngo.Nonstandard.StableBaseChange
import Langlands.Ngo.Counting.IsogenyCount
import Langlands.GroupScheme.GaloisPointRational

/-! # The stable product for a simply transitive action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint GaloisPointComparison AlgebraicGeometry.PointTopology

universe u v w

private theorem trivial_card :
    ∃ h : GroupoidCardinality.IsFinite (TwistedGroupoid (MulEquiv.refl PUnit.{1})
      (Equiv.refl PUnit.{1}) (fun _ _ => rfl)), stableCard h = 1 := by
  let T := TwistedPoint (MulEquiv.refl PUnit.{1}) (Equiv.refl PUnit.{1}) (fun _ _ => rfl)
  have : Unique T := ⟨⟨⟨PUnit.unit, 1, rfl⟩⟩, fun _ =>
    TwistedPoint.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  let : Fintype T := Fintype.ofSubsingleton default
  refine ⟨GroupoidCardinality.IsFinite.actionCategory PUnit T, ?_⟩
  unfold stableCard
  rw [GroupoidCardinality.weightedCard_actionCategory]
  simp

/-- A torsor has a finite twist groupoid of mass one even if neither the group
nor the set of geometric points is finite. No fixed base point is needed. -/
theorem stableCard_of_torsor {P : Type v} [Group P] {M : Type w} [MulAction P M]
    (σ : MulAut P) (τ : M ≃ M) (he : ∀ p x, τ (p • x) = σ p • τ x)
    (hne : Nonempty M) (ht : ∀ x y : M, ∃! p : P, p • x = y) :
    ∃ h : GroupoidCardinality.IsFinite (TwistedGroupoid σ τ he), stableCard h = 1 := by
  obtain ⟨x⟩ := hne
  obtain ⟨e, _⟩ := freeQuotient.{v,w,0,0,0} P M σ τ he PUnit PUnit
    (MulEquiv.refl _) (Equiv.refl _) (fun _ _ => rfl) 1 (fun _ => PUnit.unit)
    (fun _ => ⟨1, rfl⟩) (fun _ => ⟨x, rfl⟩) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun a b _ => by simpa using ht a b)
  obtain ⟨h, hh⟩ := trivial_card
  exact ⟨h.of_equivalence e, (stableCard_equivalence e _ h).trans hh⟩

variable (k : Type u) [Field k] [Finite k] (G H : CommGroupScheme (Spec (.of k)))
  {X Y : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) (b : SchemeAction H.toGrp Y)

/-- Nonempty geometric fibre on which the geometric point group acts simply transitively. -/
def IsGeometricTorsor (k : Type u) [Field k] (G : CommGroupScheme (Spec (.of k)))
    {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) : Prop :=
  Nonempty (RingPoint k X (AlgebraicClosure k)) ∧
    ∀ x y : RingPoint k X (AlgebraicClosure k), ∃! p : geometricPoints k G, a.act p x = y

theorem finite_of_geometricTorsor (ha : IsGeometricTorsor k G a) (n : ℕ) :
    GroupoidCardinality.IsFinite (DegreeTwists k G a n) := by
  let := geometricAction k G a
  exact (stableCard_of_torsor _ _ (degreeAction k G a n) ha.1 ha.2).choose

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

theorem degreeMass_of_geometricTorsor (ha : IsGeometricTorsor k G a) (n : ℕ) (hn : 0 < n)
    (E : Type u) [Field E] [Algebra k E] [Finite E] (hd : Module.finrank k E = n)
    (hf : GroupoidCardinality.IsFinite (DegreeTwists k G a n)) :
    degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) n hf = (neutralOrder k G E : ℂ) := by
  let := geometricAction k G a
  obtain ⟨_, hh⟩ := stableCard_of_torsor _ _ (degreeAction k G a n) ha.1 ha.2
  rw [neutralOrder_eq k G E n hn hd]
  change _ * stableCard hf = _
  rw [hh, mul_one]

/-- The point orders agree over every finite extension under an isogeny of the
neutral groups. The map need only be given on those groups. -/
theorem neutralOrder_eq_of_isogeny
    (q : finiteTypeIdentityComponent G.toGrp ⟶ finiteTypeIdentityComponent H.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left]
    (E : Type u) [Field E] [Algebra k E] [Finite E] : neutralOrder k G E = neutralOrder k H E := by
  let U := finiteTypeIdentityComponent G.toGrp
  let V := finiteTypeIdentityComponent H.toGrp
  let r := baseMap k E
  have : QuasiCompact U.X.hom := (neutralPoint k G).1
  have : Mono (finiteTypeIdentityComponentι G.toGrp).hom.hom := Over.mono_of_mono_left _
  have : IsCommMonObj U.X := isCommMonObj_of_mono (finiteTypeIdentityComponentι G.toGrp)
  let J := (CommGroupScheme.baseChange r).obj { toGrp := U }
  have : LocallyOfFiniteType J.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd U.X.hom r))
  have : QuasiCompact J.X.hom := inferInstanceAs (QuasiCompact (Limits.pullback.snd U.X.hom r))
  have : ConnectedSpace J.X.left :=
    (geometrically_iff_of_isClosedUnderIsomorphisms.mp
      (GeometricallyConnected.geometrically_connectedSpace (f := U.X.hom))) E r
  let q' := (GroupScheme.baseChange r).map q
  have hf : IsFinite q'.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @IsFinite) r q.hom.hom inferInstance
  have hs : Surjective q'.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) r q.hom.hom inferInstance
  exact (Nat.card_congr (baseChangeCoeffEquiv k E U).symm.toEquiv).trans
    ((@card_rationalPoints_of_commutative E _ _ _ J _ _ _ q' hf hs).trans
      (Nat.card_congr (baseChangeCoeffEquiv k E V).toEquiv))

/-- Paired torsor actions have equal stable products in all positive degrees
if their neutral groups are isogenous by the given map. -/
theorem degreeMass_eq_of_geometricTorsors
    (ha : IsGeometricTorsor k G a) (hb : IsGeometricTorsor k H b)
    (q : finiteTypeIdentityComponent G.toGrp ⟶ finiteTypeIdentityComponent H.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] (n : ℕ) (hn : 0 < n) :
    degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) n (finite_of_geometricTorsor k G a ha n) =
      degreeMass k H b (1 : geometricPoints k H →* ℂˣ) (fun _ => rfl) n (finite_of_geometricTorsor k H b hb n) := by
  let E := FiniteField.galoisExtension k n
  have : Finite E := Module.finite_of_finite k
  have hd := FiniteField.finrank_galoisExtension k n hn.ne'
  rw [degreeMass_of_geometricTorsor k G a ha n hn E hd, degreeMass_of_geometricTorsor k H b hb n hn E hd,
    neutralOrder_eq_of_isogeny k G H q E]

end Langlands.Ngo.Nonstandard
