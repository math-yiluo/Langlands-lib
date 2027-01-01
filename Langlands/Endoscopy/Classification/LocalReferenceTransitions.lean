import Langlands.Endoscopy.Classification.LocalReferenceAveraging

/-! Connected test actions from the transitions in a local transfer diagram. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital.Datum
open Langlands.GroupScheme HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer Hecke.TestFunction
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe t d g z

private theorem group_transport {P Q : Tests.{t,t}} (e : P = Q)
    {G : Subgroup (P.Q ≃ₗ[ℂ] P.Q)} {H : Subgroup (Q.Q ≃ₗ[ℂ] Q.Q)} (h : HEq G H) :
    ∃ b : G ≃ H, ∀ (σ : G) (f g : Q.Test),
      (b σ).val (Q.classOf f) = Q.classOf g →
      P.classOf ((testCast e).symm g) = σ.val (P.classOf ((testCast e).symm f)) := by
  subst Q
  cases eq_of_heq h
  exact ⟨Equiv.refl _, fun _ _ _ a => a.symm⟩

variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    {m : Datum k} {A : TransferCoordinate.{t,t,d}} {X : Type g} [TopologicalSpace X]
    {central : m.S.CentralMeasures} {tori : m.S.TorusMeasures}

abbrev AtCoordinate.connectedClass (c : m.AtCoordinate A) (e : rationalPoints m.H ≃ₜ X) :
    SchwartzBruhat X →ₗ[ℂ] A.stable.Q :=
  A.stable.classOf.comp (((pullback e).trans m.ordinaryEquiv.symm).trans
    (testCast c.target).symm).toLinearMap

/-- The value of the multiplier is required only on the graph of the
transition, with the ordinary extension identified by its projection. -/
def UnitWeights (U : Symmetries (m.stableSpace central tori)) : Prop :=
  ∀ a ∈ U.members, ∀ y : rationalPoints m.H, a.C.weight (a.C.base.symm y) y = 1

def motion (e : rationalPoints m.H ≃ₜ X)
    (a : Symmetry (m.stableSpace central tori)) : X ≃ₜ X :=
  e.symm.trans (a.C.base.symm.trans e)

omit [CharZero k] in
theorem transition_test (e : rationalPoints m.H ≃ₜ X)
    {U : Symmetries (m.stableSpace central tori)} (unit : UnitWeights U)
    {a : Symmetry (m.stableSpace central tori)} (ha : a ∈ U.members) (f : SchwartzBruhat X) :
    a.C.tests (Rational.test m.ordinary (pullback e f)) =
      Rational.test m.ordinary (pullback e (pullback (motion e a) f)) := by
  apply Subtype.ext
  funext y
  have eq : a.C.base (m.E.project (a.C.base.symm y)) = m.E.project y := by
    exact (congrArg a.C.base (m.ordinary.project _)).trans
      ((a.C.base.apply_symm_apply y).trans (m.ordinary.project y).symm)
  refine (a.C.tests_apply _ eq).trans ?_
  refine (congrArg (fun z : ℂˣ => (z : ℂ) * f (e (a.C.base.symm y))) (unit a ha y)).trans ?_
  refine (one_mul (f (e (a.C.base.symm y)))).trans ?_
  exact congrArg (fun z => f (e (a.C.base.symm z))) (e.symm_apply_apply y).symm

namespace AtCoordinate
variable (c : m.AtCoordinate A) (e : rationalPoints m.H ≃ₜ X)

/-- Representatives for the actual automorphisms on classes. Different
members of the symmetry family may act identically on classes. -/
theorem representatives (laws : DescentLaws.{t}) {U : Symmetries (m.stableSpace central tori)}
    (top : HEq A.topGroup (U.group laws)) (unit : UnitWeights U) :
    ∃ b : A.topGroup → U.members, Function.Injective b ∧
      ∀ σ f, c.connectedClass e (pullback (motion e (b σ).val) f) =
        σ.val (c.connectedClass e f) := by
  obtain ⟨i,hi⟩ := group_transport c.target top
  have rep (σ : A.topGroup) : ∃ a : U.members, a.val.action laws = (i σ).val := by
    obtain ⟨a,ha,eq⟩ := (i σ).property
    exact ⟨⟨a,ha⟩,eq⟩
  choose b hb using rep
  refine ⟨b,?_,fun σ f => ?_⟩
  · intro α β eq
    apply i.injective
    apply Subtype.ext
    exact (hb α).symm.trans ((congrArg (fun a : U.members => a.val.action laws) eq).trans (hb β))
  · refine hi σ (Rational.test m.ordinary (pullback e f))
      (Rational.test m.ordinary (pullback e (pullback (motion e (b σ).val) f))) ?_
    exact (DFunLike.congr_fun (hb σ).symm ((m.S.tests m.conv).classOf
      (Rational.test m.ordinary (pullback e f)))).trans
        (((b σ).val.onTests laws _).trans (congrArg (m.S.tests m.conv).classOf
          (transition_test e unit (b σ).property f)))

theorem realizes_motion (laws : DescentLaws.{t}) {U : Symmetries (m.stableSpace central tori)}
    (top : HEq A.topGroup (U.group laws)) (unit : UnitWeights U)
    {a : Symmetry (m.stableSpace central tori)} (ha : a ∈ U.members) :
    ∃ σ : A.topGroup, ∀ f, c.connectedClass e (pullback (motion e a) f) =
      σ.val (c.connectedClass e f) := by
  obtain ⟨i,hi⟩ := group_transport c.target top
  obtain ⟨σ,hσ⟩ := i.surjective ⟨a.action laws,a,ha,rfl⟩
  refine ⟨σ,fun f => hi σ (Rational.test m.ordinary (pullback e f))
    (Rational.test m.ordinary (pullback e (pullback (motion e a) f))) ?_⟩
  exact (DFunLike.congr_fun (congrArg Subtype.val hσ) ((m.S.tests m.conv).classOf
    (Rational.test m.ordinary (pullback e f)))).trans
      ((a.onTests laws _).trans (congrArg (m.S.tests m.conv).classOf
        (transition_test e unit ha f)))

def actionOfProjection (laws : DescentLaws.{t}) {U : Symmetries (m.stableSpace central tori)}
    (top : HEq A.topGroup (U.group laws)) (unit : UnitWeights U) (proj : A.TopProjection) :
    A.TestAction (c.connectedClass e) where
  proj := proj
  move σ := motion e ((c.representatives e laws top unit).choose σ).val
  act := (c.representatives e laws top unit).choose_spec.2

def testAction (laws : DescentLaws.{t}) {U : Symmetries (m.stableSpace central tori)}
    (top : HEq A.topGroup (U.group laws)) (unit : UnitWeights U) (fin : U.members.Finite)
    (proj : A.LocalProjection) (symm : A.RestrictionSymmetry) :
    A.TestAction (c.connectedClass e) :=
  let _ := fin.to_subtype
  let _ := Finite.of_injective _ (c.representatives e laws top unit).choose_spec.1
  c.actionOfProjection e laws top unit (A.topProjection proj symm)

end AtCoordinate

def changeSpace {Y V : StableSpace k} (h : Y = V) (U : Symmetries Y) : Symmetries V :=
  h ▸ U

theorem changeSpace_group {Y V : StableSpace k} (h : Y = V) (U : Symmetries Y)
    (laws : DescentLaws.{t}) : HEq (U.group laws) ((changeSpace h U).group laws) := by
  subst V
  rfl

/-- Use the symmetries at the top of the diagram itself, transporting
them to the stable space of the ordinary matching datum. -/
def geometricAction {Z : LocalFamily.{t,d} k} {R : RowLaws.{t}}
    (G : Z.GeometricTransfer.{t,d,z} R) (ss : LeviSemisimpleDescentStatement.{t})
    (rows : LocalRowComparisonStatement.{t,d}) (i : Z.Ell)
    (c : m.AtCoordinate (G.coordinate ss rows i)) (e : rationalPoints m.H ≃ₜ X)
    (h : Z.Y (Z.top i) = m.stableSpace central tori)
    (unit : UnitWeights (changeSpace h (Z.sym (Z.top i))))
    (fin : (changeSpace h (Z.sym (Z.top i))).members.Finite)
    (symm : (G.coordinate ss rows i).RestrictionSymmetry) :
    (G.coordinate ss rows i).TestAction (c.connectedClass e) :=
  c.testAction e R.toDescentLaws (changeSpace_group h _ _) unit fin
    (G.localProjection ss rows i) symm

end Langlands.Endoscopy.Classification.PacketTable.Orbital.Datum
