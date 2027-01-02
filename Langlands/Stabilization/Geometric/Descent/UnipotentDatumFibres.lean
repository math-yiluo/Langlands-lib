import Langlands.Stabilization.Geometric.Descent.UnipotentSourceLabels
import Langlands.Stabilization.Geometric.Descent.UnipotentSourceFibre

/-! # Counting unipotent source fibres on endoscopic data -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

universe s t

namespace Langlands.Stabilization.Geometric.Descent.UnipotentSource

open Parameter

attribute [local instance] EllipticRepresentatives.group EllipticRepresentatives.topology
  EllipticRepresentatives.localGroup EllipticRepresentatives.localTopology

variable {F : Type} [Field F] [NumberField F] {C : Component F} {x : C.points}
    {J : Type t} (T : J → RationalTerm.{s} C x)
    {P : CoefficientSystem.{0,0,0,0} F} {W : P.Resolved} {A : CoefficientCase.{0,0,0,0} F}

/-- The dual diagram is specified once per datum. -/
def DatumWeight (V : WeightCoordinates (A := A.setting) A.C.proper) (R : RationalTerm.{s} C x) :
    Option A.C.proper.reps.Index → Prop
  | none => R.B.D.dual = R.R.dual
  | some e => Nonempty (ExtensionWeight R.data (V.data e))

/-- Match each contributing datum to a parameter, then identify the
visible stable labels at that datum with the unipotent indices. -/
structure DatumMap (L : Labels T A.V) (hA : A ∈ W.cases) where
  toral : ∀ e, (A.C.proper.aux e).ToralImages
  coordinates : WeightCoordinates (A := A.setting) A.C.proper
  rep : Option A.C.proper.reps.Index → Option J
  onto : ∀ j, ∃ e, rep e = some j
  dual : ∀ e j, rep e = some j → DatumWeight coordinates (T j) e
  labels : ∀ e j, rep e = some j → Visible hA e ≃ (T j).U
  paired : ∀ e j (h : rep e = some j) d,
    StableLeviLabel.Related W (stable hA e d) (L.stable j (labels e j h d))

variable {T} {L : Labels T A.V} {hA : A ∈ W.cases}

namespace DatumMap

variable (M : DatumMap T L hA)

abbrev Fibre (j : J) := {e // M.rep e = some j}

def slot (e : Option A.C.proper.reps.Index) (d : Visible hA e) : Option (Σ j, (T j).U) :=
  match h : M.rep e with
  | none => none
  | some j => some ⟨j, M.labels e j h d⟩

theorem slot_some_iff (e : Option A.C.proper.reps.Index) (d : Visible hA e)
    (j : J) (u : (T j).U) :
    M.slot e d = some ⟨j,u⟩ ↔ ∃ h : M.rep e = some j, M.labels e j h d = u := by
  unfold slot
  split
  next h => simp [h]
  next k h =>
    constructor
    · intro he
      obtain rfl : k = j := (Sigma.mk.inj (Option.some.inj he)).1
      exact ⟨h, eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2⟩
    · rintro ⟨hk,rfl⟩
      obtain rfl := Option.some.inj (h.symm.trans hk)
      rfl

theorem slot_none_iff (e : Option A.C.proper.reps.Index) (d : Visible hA e) :
    M.slot e d = none ↔ M.rep e = none := by
  unfold slot
  split <;> rename_i h <;> simp [h]

def target (i : Index A) := M.slot (read hA M.toral i).1 (read hA M.toral i).2

theorem exists_over (e : Option A.C.proper.reps.Index) (j : J) (h : M.rep e = some j)
    (u : (T j).U) : ∃ i, M.target i = some ⟨j,u⟩ ∧ (read hA M.toral i).1 = e := by
  obtain ⟨i,hi⟩ := read_surjective hA M.toral ⟨e,(M.labels e j h).symm u⟩
  refine ⟨i, ?_, congrArg Sigma.fst hi⟩
  unfold target
  rw [hi]
  exact (M.slot_some_iff _ _ _ _).mpr ⟨h, (M.labels e j h).apply_symm_apply u⟩

def correspondence : Correspondence T L hA where
  coordinates := M.coordinates
  target := M.target
  cover j u := by
    obtain ⟨e,h⟩ := M.onto j
    obtain ⟨i,hi,_⟩ := M.exists_over e j h u
    exact ⟨i,hi⟩
  dual i j u hi := by
    obtain ⟨h,_⟩ := (M.slot_some_iff _ _ _ _).mp hi
    have hd := M.dual _ _ h
    cases i <;> exact hd
  related i j u hi := by
    obtain ⟨h,rfl⟩ := (M.slot_some_iff _ _ _ _).mp hi
    rw [← read_label hA M.toral i]
    exact M.paired _ _ h _

private theorem slot_unique {a b : Σ e, Visible hA e} (he : a.1 = b.1)
    {j : J} {u : (T j).U} (ha : M.slot a.1 a.2 = some ⟨j,u⟩)
    (hb : M.slot b.1 b.2 = some ⟨j,u⟩) : a = b := by
  rcases a with ⟨e,d⟩
  rcases b with ⟨f,c⟩
  change e = f at he
  subst f
  obtain ⟨h,hd⟩ := (M.slot_some_iff _ _ _ _).mp ha
  obtain ⟨_,hc⟩ := (M.slot_some_iff _ _ _ _).mp hb
  exact congrArg (Sigma.mk e) ((M.labels e j h).injective (hd.trans hc.symm))

/-- Fixing a unipotent index in a parameter fibre leaves exactly one
source occurrence per datum in that fibre. -/
def fibreEquiv (j : J) (u : (T j).U) : M.correspondence.Fibre j u ≃ M.Fibre j := by
  let f : M.correspondence.Fibre j u → M.Fibre j := fun i =>
    ⟨(read hA M.toral i.val).1, ((M.slot_some_iff _ _ _ _).mp i.property).choose⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b he
    exact Subtype.ext (read_injective hA M.toral
      (M.slot_unique (congrArg Subtype.val he) (j := j) (u := u) a.property b.property))
  · intro e
    obtain ⟨i,hi,he⟩ := M.exists_over e.val j e.property u
    exact ⟨⟨i,hi⟩, Subtype.ext he⟩

theorem card_of_injective (j : J) (hi : ∀ e f, M.rep e = some j → M.rep f = some j → e = f) :
    Nat.card (M.Fibre j) = 1 := by
  obtain ⟨e,he⟩ := M.onto j
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => Subtype.ext (hi _ _ a.property b.property)⟩, ⟨⟨e,he⟩⟩⟩

variable (hm : A.C.proper.Matches) (z : AdelicallyConjugateClasses (F := F) (G := C.G) x)
    (V : (A.D.Γ → ℂ) → ℂ)

/-- Evaluate the transfer in ordinary coordinates before taking the
measured component sum. -/
def value (hm : A.C.proper.Matches) (V : (A.D.Γ → ℂ) → ℂ)
    (e : Option A.C.proper.reps.Index) (d : Visible hA e) : ℂ :=
  V ((tests hA hm e).entry d.val)

theorem transfer
    (hout : ∀ e, M.rep e = none → ∀ d : Visible hA e, value hm V e d = 0)
    (hin : ∀ e j (h : M.rep e = some j) d, value hm V e d =
      (Nat.card (M.Fibre j) : ℂ)⁻¹ * (T j).factor z (M.labels e j h d)) :
    M.correspondence.Transfer z (fun b => V (A.D.transfer b)) := by
  have he (i : Index A) : V (A.D.transfer (image i)) =
      value hm V (read hA M.toral i).1 (read hA M.toral i).2 :=
    congrArg V (funext (entry hA M.toral hm i)).symm
  constructor
  · intro i hi
    exact (he i).trans (hout _ ((M.slot_none_iff _ _).mp hi) _)
  · intro i j u hi
    obtain ⟨h,rfl⟩ := (M.slot_some_iff _ _ _ _).mp hi
    rw [Nat.card_congr (M.fibreEquiv _ _)]
    exact (he i).trans (hin _ _ h _)

theorem transfer_of_injective
    (hi : ∀ j e f, M.rep e = some j → M.rep f = some j → e = f)
    (hout : ∀ e, M.rep e = none → ∀ d : Visible hA e, value hm V e d = 0)
    (hin : ∀ e j (h : M.rep e = some j) d, value hm V e d =
      (T j).factor z (M.labels e j h d)) :
    M.correspondence.Transfer z (fun b => V (A.D.transfer b)) := by
  apply M.transfer hm z V hout
  intro e j h d
  rw [M.card_of_injective j (hi j), Nat.cast_one, inv_one, one_mul, hin e j h d]

end DatumMap
end Langlands.Stabilization.Geometric.Descent.UnipotentSource
