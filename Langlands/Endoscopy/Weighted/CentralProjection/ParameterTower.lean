import Langlands.Endoscopy.Weighted.CentralProjection.FixedDual
import Langlands.Endoscopy.Weighted.EndoscopicLifts
import Langlands.Endoscopy.Weighted.StableTower

/-! # The trivial-datum recursion on fixed centres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

universe u v w

/-- A set of ambient roots containing the fixed Levi roots. -/
abbrev Node {I : Type*} (M : Set I) := {R : Set I // M ⊆ R}

namespace CorootSystem

variable {I T : Type*} [CommGroup T] {M : Set I} (A : CorootSystem I T) (R : Node M)

/-- Trivial initial parameter at a node. -/
def parameters : LiftCoset T where
  s := 1
  fixedG := A.center R.val
  fixedM := A.center M
  fixed_le := fun _ h => ⟨h.1, fun i hi => h.2 i (R.property hi)⟩

/-- Use a representative in the fixed Levi centre. -/
def rep (q : (A.parameters R).Lift) : A.center M := q.property.choose

theorem rep_class (q : (A.parameters R).Lift) :
    QuotientGroup.mk (A.rep R q).val = q.val := by
  have h := q.property.choose_spec
  change QuotientGroup.mk ((1 : T) * (A.rep R q).val) = q.val at h
  rwa [one_mul] at h

/-- Exactly the dual roots centralizing the parameter survive. -/
def child (q : (A.parameters R).Lift) : Node M :=
  ⟨{i | i ∈ R.val ∧ A.eval i (A.rep R q).val = 1},
    fun i hi => ⟨R.property hi, (A.rep R q).property.2 i hi⟩⟩

def lifts : EndoscopicLifts T where
  toLiftCoset := A.parameters R
  G := A.center R.val
  M := A.center M
  G_le_M := (A.parameters R).fixed_le
  fixedG_le := le_rfl
  fixedM_le := le_rfl
  M' := A.center M
  levi_elliptic := by rw [centerIndex, Subgroup.relIndex_self]; decide
  induced q := A.center (A.child R q).val

/-- Keep all elliptic parameters except the identity class. -/
abbrev Proper := {q : (A.lifts R).inducedElliptic // q.val ≠ (A.parameters R).base}

private lemma child_ssubset (s : A.Proper R) : (A.child R s.val.val).val ⊂ R.val := by
  refine ⟨fun i hi => hi.1, fun h => s.property ?_⟩
  apply Subtype.ext
  rw [← A.rep_class R s.val.val]
  change QuotientGroup.mk _ = QuotientGroup.mk (1 : T)
  rw [QuotientGroup.mk_one, QuotientGroup.eq_one_iff]
  exact ⟨(A.rep R s.val.val).property.1, fun i hi => (h hi).2⟩

def HasFiniteLifts (M : Set I) : Prop := ∀ R : Node M, Finite (A.lifts R).inducedElliptic

/-- Root counts decrease at every proper lift. The denominator is the full
relative index in the fixed centre of the child. -/
def tower [Finite I] (h : A.HasFiniteLifts M) : StableTower (Node M) where
  dim R := R.val.ncard
  proper R := A.Proper R
  finite R := by
    letI := h R
    exact Fintype.ofFinite _
  child R s := A.child R s.val.val
  decrease R s := Set.ncard_lt_ncard (A.child_ssubset R s) (Set.toFinite _)
  index R s := (A.lifts R).ambientIndex s.val
  nonzero _ s := s.val.property

end CorootSystem

/-- For a homomorphism surjective on fixed points and preserving each root
value, the actual parameter quotients correspond. The same is true at every
child, with the same centre index and distinguished class. -/
def ParameterTowerStatement : Prop :=
  (∀ {I : Type u} {T : Type v} [CommGroup T] [Finite I] (A : CorootSystem I T) (M : Set I),
    A.HasFiniteLifts M ∧ ∀ R : Node M,
      A.child R (A.parameters R).base = R ∧
      ∀ (q : (A.parameters R).Lift) (z : T), QuotientGroup.mk z = q.val →
        (A.child R q).val = {i | i ∈ R.val ∧ A.eval i z = 1}) ∧
  ∀ {I : Type u} {T : Type v} {U : Type w} [CommGroup T] [CommGroup U] [Finite I]
    (A : CorootSystem I T) (B : CorootSystem I U) (f : T →* U),
    A.fixed.map f = B.fixed → (∀ i x, B.eval i (f x) = A.eval i x) →
    ∀ (M : Set I),
    (∀ R : Node M, ∃ e : (A.parameters R).Lift ≃ (B.parameters R).Lift,
      e (A.parameters R).base = (B.parameters R).base ∧
      ∀ q, (e q).val = QuotientGroup.mk (f (A.rep R q).val) ∧
        A.child R q = B.child R (e q) ∧
        centerIndex (A.lifts R).G ((A.lifts R).induced q) =
          centerIndex (B.lifts R).G ((B.lifts R).induced (e q))) ∧
    ∀ (hA : A.HasFiniteLifts M) (hB : B.HasFiniteLifts M),
      (A.tower hA).Matches (B.tower hB) Eq (fun _ _ => 1)

end Langlands.Endoscopy.Weighted.CentralProjection
