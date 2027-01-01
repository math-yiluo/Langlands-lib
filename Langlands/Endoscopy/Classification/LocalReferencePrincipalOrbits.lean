import Langlands.Endoscopy.Classification.LocalReferenceMeasured
import Langlands.Endoscopy.Classification.LocalAubertCommon
import Langlands.Endoscopy.Classification.OrderedDescentProof
import Langlands.Endoscopy.Classification.OrderedRestriction

/-! Principal target entries from the measured rows of ordered restriction. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Packet PrincipalCuts
open _root_.CategoryTheory Hecke.TestFunction
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a t d
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

namespace Principal
attribute [local instance high] LocalGroup.conjugation
variable {L H : LocalGroup.{g}} {θ : MulAut L.X} (C : Principal F L H θ)
    {row : H.ConjugacyRow} (J : LocalGroup.Ambient H.identity row)

/-- One representative for each term of the measured connected row,
with the prescribed discriminants and conjugacy quotient measures. -/
structure StableList where
  point : Regular (Iso.refl C.m.H)
  reps : Fin row.count ≃ ↥(C.m.S.representatives point).reps
  matchOrbit : ∀ j, (Rational.target C.m.ordinary C.m.conv (reps j).val).Corresponds
    (A' := H.acted H.identity) (τ := 1) C.group (fun _ => rfl) (J.orbit j)
  weight : ∀ j, (row.term j).weight = ((J.orbit j).discriminant : ℂ)

namespace StableList
variable {C J} (A : C.StableList J)

include A in
theorem coefficient (j : Fin row.count) : J.coeff j = 1 := by
  have ne : ((J.orbit j).discriminant : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (J.orbit j).positive.ne'
  exact (congrArg (· / ((J.orbit j).discriminant : ℂ)) (A.weight j)).trans (div_self ne)

theorem term (j : Fin row.count) (h : SchwartzBruhat (connected H).X) :
    (J.orbit j).value h = C.m.S.normalized C.m.conv (A.reps j).val
      (Rational.test C.m.ordinary (pullback C.group.toHomeomorph h)) := by
  have orb := (A.matchOrbit j).value_eq C.targetMeasure.map_eq
    (f := pullback C.group.toHomeomorph h) (f' := h) (fun _ => rfl)
  exact orb.symm.trans (Rational.target_value C.m.ordinary C.m.conv (A.reps j).val _)

theorem orbital (h : SchwartzBruhat (connected H).X) :
    H.orbital row (SchwartzBruhat.extendZero H.identity.isOpen h) =
      (C.m.S.tests C.m.conv).orbital A.point
        (Rational.test C.m.ordinary (pullback C.group.toHomeomorph h)) := by
  refine (LocalGroup.Measured.eval_eq J _ h (fun z =>
    (SchwartzBruhat.extendZero_apply_subtype H.identity.isOpen h z).symm)).symm.trans ?_
  change (∑ j, J.coeff j * (J.orbit j).value h) =
    (∑ p ∈ (C.m.S.representatives A.point).reps, C.m.S.normalized C.m.conv p) _
  rw [LinearMap.sum_apply, ← Finset.sum_attach (C.m.S.representatives A.point).reps]
  apply Fintype.sum_equiv A.reps
  intro j
  exact (congrArg (· * (J.orbit j).value h) (A.coefficient j)).trans
    ((one_mul _).trans (A.term j h))

theorem atCoordinate {T : TransferCoordinate.{t,t,d}} (c : C.m.AtCoordinate T)
    (h : SchwartzBruhat (connected H).X) :
    H.orbital row (SchwartzBruhat.extendZero H.identity.isOpen h) =
      T.stable.orbital (Datum.indexBack c.target A.point) ((C.connectedEquiv c).symm h) := by
  let f := Rational.test C.m.ordinary (pullback C.group.toHomeomorph h)
  refine (A.orbital h).trans (Eq.trans ?_
    (Datum.indexBack_eval c.target A.point ((C.connectedEquiv c).symm h)).symm)
  exact congrArg ((C.m.S.tests C.m.conv).orbital A.point)
    ((Datum.testCast c.target).apply_symm_apply f).symm

end StableList
end Principal

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {M : Multiset B.C.Block} {I : Type g}

namespace Atlas
variable (U : Atlas F D) (q : B.Side x M)
    {row : I → (B.group q.key).ConjugacyRow}

/-- Use the connected acting subgroup at the zero component. -/
def connectedRows (J : ∀ δ, LocalGroup.Ambient (B.acting q.key 0) (row δ)) :
    ∀ δ, LocalGroup.Ambient (B.group q.key).identity (row δ) :=
  B.acting_zero q.key ▸ J

def factorOfOrbits {T : TransferCoordinate.{t,t,d}}
    (C : Principal F (D.gl q.key).glGroup (B.group q.key) (D.gl q.key).twist)
    (look : U.principal ⟨q.key,(D.gl q.key).principal⟩ = some C)
    (c : C.m.AtCoordinate T)
    (J : ∀ δ, LocalGroup.Ambient (B.acting q.key 0) (row δ))
    (lists : ∀ δ, C.StableList (connectedRows q J δ)) :
    U.FactorEntry q row T where
  chart := C
  installed := look
  coord := c
  point δ := Datum.indexBack c.target (lists δ).point
  orbit δ h _ := (lists δ).atCoordinate c h

end Atlas
end Langlands.Endoscopy.Classification.PacketTable.Orbital
