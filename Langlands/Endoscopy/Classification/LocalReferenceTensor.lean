import Langlands.Endoscopy.Classification.LocalAubertReferenceChart

/-! Stable tensor evaluations for a measured reference chart. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.GroupScheme HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer
open LocalGroup.OrderedOrbits _root_.CategoryTheory Hecke.TestFunction
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o a t d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {s : Packet.A (B.P x).I}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}

namespace Orbital
variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

namespace Datum
variable {P Q : Tests.{t,t}}

def indexBack (e : P = Q) : Q.Index ≃ P.Index := by
  subst Q
  exact Equiv.refl _

theorem indexBack_eval (e : P = Q) (j : Q.Index) (f : P.Test) :
    P.eval (indexBack e j) (P.classOf f) = Q.orbital j (testCast e f) := by
  subst Q
  rfl

end Datum

namespace Atlas
variable {M : Multiset B.C.Block} (p : B.Side x M)

abbrev factorPoints : (connected (B.Y.group p.factor.param.group)).X ≃ₜ*
    (connected (B.group p.key)).X :=
  connectedMap (B := B) (congrArg ECR.Parameter.group p.eq.symm)

theorem factorTarget_apply (h : SchwartzBruhat (connected (B.group p.key)).X)
    (y : (connected (B.Y.group p.factor.param.group)).X) :
    (factorTarget p h).val y.val = h (factorPoints p y) := by
  refine (connectedMap_test (B := B) (congrArg ECR.Parameter.group p.eq.symm)
    (factorTarget p h) y).trans ?_
  have e : cast (congrArg B.S.ConnectedTest (congrArg ECR.Parameter.group p.eq.symm))
      (factorTarget p h) = p.atKey rfl (factorTarget p h) := by
    exact cast_eq_iff_heq.mpr (by
      unfold Side.atKey
      exact (eqRec_heq _ _).symm)
  rw [e, restrict_factorTarget]

end Atlas

namespace Charts
variable {C : Charts k D (D.choice x s)}

abbrev productSpace (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) :=
  (connected (B.group (D.choice x s).pos.key)).X × (connected (B.group (D.choice x s).neg.key)).X

def orderedPoints (C : Charts k D (D.choice x s)) :
    rationalPoints C.ord.m.H ≃ₜ productSpace D x s :=
  C.ord.product.toHomeomorph.trans
    ((Atlas.factorPoints (D.choice x s).pos).toHomeomorph.prodCongr
      (Atlas.factorPoints (D.choice x s).neg).toHomeomorph)

namespace ReferenceData
variable (R : C.ReferenceData.{u,v,w,i,g,r,o,a,t,d})

/-- Connected product coordinates in positive, negative order. -/
def productTestsEquiv : SchwartzBruhat (productSpace D x s) ≃ₗ[ℂ] R.ambient.stable.Test :=
  ((pullback C.orderedPoints).trans C.ord.m.ordinaryEquiv.symm).trans
    (Datum.testCast R.coord.target).symm

def productClass : SchwartzBruhat (productSpace D x s) →ₗ[ℂ] R.ambient.stable.Q :=
  R.ambient.stable.classOf.comp R.productTestsEquiv.toLinearMap

theorem onto : Function.Surjective R.productClass := by
  intro y
  obtain ⟨t,rfl⟩ := R.ambient.stable.kernel.mkQ_surjective y
  obtain ⟨f,rfl⟩ := R.productTestsEquiv.surjective t
  exact ⟨f,rfl⟩

/-- Read the stable row at the selected rational index, even on a class
outside the projected image. -/
def stableReading (δ : R.O.Regular) : R.ambient.stable.Q →ₗ[ℂ] ℂ :=
  R.ambient.stable.eval (Datum.indexBack R.coord.target (R.pick δ).val)

variable [CharZero k]

theorem projected_reading (ep : B.TrivialEndpoint) {y : R.ambient.stable.Q}
    (hy : y ∈ R.ambient.projected) (δ : R.O.Regular) :
    (R.chart ep).values y δ = R.stableReading δ y := by
  obtain ⟨f,hf⟩ := R.ambient.backward hy
  obtain ⟨t,rfl⟩ := R.ambient.stable.kernel.mkQ_surjective y
  have eq := (R.coord.equations f t).mpr hf (R.pick δ)
  exact (hf (R.point δ)).trans (((R.coord.row (R.pick δ)).choose_spec f).trans
    (eq.symm.trans (Datum.indexBack_eval R.coord.target (R.pick δ).val t).symm))

variable (p : SchwartzBruhat (connected (B.group (D.choice x s).pos.key)).X)
    (n : SchwartzBruhat (connected (B.group (D.choice x s).neg.key)).X)

omit [CharZero k] in
private theorem tensor_test :
    pullback C.orderedPoints (SchwartzBruhat.tensor p n) =
      C.ord.target (Atlas.factorTarget (D.choice x s).pos p).val
        (Atlas.factorTarget (D.choice x s).neg n).val := by
  apply Subtype.ext
  funext z
  exact congrArg₂ (· * ·)
    (Atlas.factorTarget_apply (D.choice x s).pos p (C.ord.product z).1).symm
    (Atlas.factorTarget_apply (D.choice x s).neg n (C.ord.product z).2).symm

theorem target_value (h : (C.atlas.table.E x s).Tests) (j : C.ord.m.N.rows C.ord.m.E) :
    R.O.target (R.classes.row j) (Transfers.OrderedCuts.pair
      (D := C.atlas.table) (x := x) (s := s) h) =
      (C.ord.m.S.tests C.ord.m.conv).orbital j.val
        (Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val)) := by
  have src := R.classes.sourceTest_of_orbits R.source C.ord.m.trivial (C.ord.source_apply 0)
  have tgt : R.classes.TargetTest (Transfers.OrderedCuts.pair
      (D := C.atlas.table) (x := x) (s := s) h)
      (Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val)) :=
    R.classes.targetTest_of_product R.product (C.atlas.target_apply C.ord h)
  have eq := ((orderedOrbital R.classes src tgt).1 j).2
  have norm := (((Transfer.matching C.ord.m.X.G C.ord.m.H C.ord.m.H C.ord.m.X.α
    (Iso.refl C.ord.m.H) (Iso.refl C.ord.m.H) C.ord.m.N C.ord.m.X.D C.ord.m.E
    C.ord.m.S C.ord.m.A C.ord.m.measures).2.2 C.ord.m.X.d C.ord.m.conv C.ord.m.reps).1
    j (C.ord.m.reps j) (C.ord.m.S.representatives j.val) (C.ord.source 0)
    (Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val))).1
  exact eq.trans ((congrArg (fun c : ℂ => c * Transfer.stableOrbitalIntegral C.ord.m.S
    j.val (C.ord.m.S.representatives j.val)
    (Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val))) (R.scale j)).trans norm.symm)

theorem tensor_value (δ : R.O.Regular) :
    R.stableReading δ (R.productClass (SchwartzBruhat.tensor p n)) =
      R.pos.principal.read δ (R.left.stable.classOf (R.pos.tests.symm p)) *
      R.neg.principal.read δ (R.right.stable.classOf (R.neg.tests.symm n)) := by
  let h : (C.atlas.table.E x s).Tests :=
    ⟨Atlas.factorTarget (D.choice x s).pos p, Atlas.factorTarget (D.choice x s).neg n⟩
  have e := R.target_value h (R.pick δ)
  have er : R.classes.row (R.pick δ) = δ := (R.classes.covers δ).choose_spec
  rw [er] at e
  refine (Datum.indexBack_eval R.coord.target (R.pick δ).val
    (R.productTestsEquiv (SchwartzBruhat.tensor p n))).trans ?_
  have et : Datum.testCast R.coord.target (R.productTestsEquiv (SchwartzBruhat.tensor p n)) =
      Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val) :=
    ((Datum.testCast R.coord.target).apply_symm_apply
      (C.ord.m.ordinaryEquiv.symm (pullback C.orderedPoints (SchwartzBruhat.tensor p n)))).trans
        (congrArg C.ord.m.ordinaryEquiv.symm (tensor_test (C := C) p n))
  refine (congrArg ((C.ord.m.S.tests C.ord.m.conv).orbital (R.pick δ).val) et).trans
    (e.symm.trans ?_)
  have l := R.pos.read δ (R.pos.tests.symm p)
  have r := R.neg.read δ (R.neg.tests.symm n)
  rw [R.pos.tests.apply_symm_apply] at l
  rw [R.neg.tests.apply_symm_apply] at r
  exact (Distribution.tensor_apply_tensor _ _ _ _).trans (congrArg₂ (· * ·) l r)

end ReferenceData
end Charts
end Orbital
end Langlands.Endoscopy.Classification.PacketTable
