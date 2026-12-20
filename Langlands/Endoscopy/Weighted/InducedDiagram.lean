import Langlands.Endoscopy.Weighted.RootInduction
import Langlands.Endoscopy.Weighted.StandardTransfer
import Langlands.Endoscopy.Weighted.PairedWeightSpaces

/-! # Stable subtraction on the reachable induced root systems -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection

universe a b c

namespace StableTower

variable {α : Type*} (T : StableTower α)

/-- The descendants of a set of initial nodes, including those nodes. -/
inductive Reachable (B : Set α) : α → Prop
  | initial {x : α} : x ∈ B → Reachable B x
  | step {x : α} : Reachable B x → ∀ s : T.proper x, Reachable B (T.child x s)

/-- Keep every proper term, restricting the node type to the descendants. -/
def below (B : Set α) : StableTower {x // T.Reachable B x} where
  dim x := T.dim x.val
  proper x := T.proper x.val
  finite x := T.finite x.val
  child x s := ⟨T.child x.val s, x.property.step s⟩
  decrease x s := T.decrease x.val s
  index x := T.index x.val
  nonzero x := T.nonzero x.val

theorem stable_below (B : Set α) (J : α → ℂ) (i : {x // T.Reachable B x}) :
    (T.below B).stable (fun x => J x.val) i = T.stable J i.val := by
  rw [(T.below B).stable_eq, T.stable_eq]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [stable_below B J ((T.below B).child i s)]
  rfl
termination_by T.dim i.val
decreasing_by exact T.decrease i.val s

end StableTower

variable {D : BasedDatum.{a,b,c}} {Γ : Type*} [Group Γ]
  {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}

/-- The full root recursion for the trivial datum of the endoscopic Levi. -/
def rootTower (ρ : Γ →* D.datum.Aut) (S : Set D.I) : StableTower (Node S) :=
  (originalSystem D ρ).tower ((parameterTower.{a,c,0}.1 (originalSystem D ρ) S).1)

namespace RootInduction

variable (E : RootInduction ρ σ S M)

/-- Several elliptic lifts can enter at the same node. -/
def starts : Set (Node S) := Set.range (fun q : E.lifts.inducedElliptic => E.node q.val)

abbrev Row := {R : Node S // (rootTower ρ S).Reachable E.starts R}

def tower : StableTower E.Row := (rootTower ρ S).below E.starts

/-- Entry of a parameter in the stable recursion. -/
def entry (q : E.lifts.inducedElliptic) : E.Row :=
  ⟨E.node q.val, .initial ⟨q, rfl⟩⟩

theorem row_inter (i : E.Row) : i.val.val ∩ M = S := by
  obtain ⟨R, h⟩ := i
  change R.val ∩ M = S
  induction h with
  | initial h =>
    obtain ⟨q, rfl⟩ := h
    exact E.node_inter q.val
  | @step R _ s ih =>
    exact Set.Subset.antisymm
      (fun _ hi => ih ▸ (show _ ∈ R.val ∩ M from ⟨hi.1.1, hi.2⟩))
      (Set.subset_inter ((rootTower ρ S).child R s).property E.subset)

end RootInduction

/-- Integral root and coroot coordinates for a stable summand. The action
on the subsystem uses the Levi twist on the common torus. -/
structure InducedDatum (ρ : Γ →* D.datum.Aut) {S : Set D.I} (R : Node S) where
  H : BasedDatum.{a,b,c}
  η : Γ →* H.datum.Aut
  T : Set H.I
  restrict : ParameterRestriction ρ η S T
  index : H.I ≃ R.val
  root (i : H.I) : restrict.e (H.datum.root i) = D.datum.root (index i)
  pairing (i : H.I) (x : H.X) :
    H.datum.toLinearMap x (H.datum.coroot i) =
      D.datum.toLinearMap (restrict.e x) (D.datum.coroot (index i))
  action (g : Γ) (x : H.X) :
    restrict.e ((η g).weightEquiv x) = (ρ g).weightEquiv (restrict.e x)
  roots (i : H.I) : i ∈ T ↔ (index i).val ∈ S
  levi : IsLevi H η T

/-- The common Euclidean space, using pullback on the character lattice. -/
def InducedDatum.frame {V : Type*} [AddCommGroup V] [Module ℝ V]
    {R : Node S} (A : InducedDatum ρ R) (e : V ≃ₗ[ℝ] RealCocharacters D) :
    V ≃ₗ[ℝ] RealCocharacters A.H :=
  e.trans (LinearEquiv.congrLeft ℝ ℝ (A.restrict.e.baseChange ℤ ℚ _ _).symm)

abbrev InducedDiagram (E : RootInduction ρ σ S M) :=
  ∀ i : E.Row, InducedDatum ρ i.val

/-- Fill the transfer diagram with the induced data, finite parameter
quotient, fixed centre indices and the full proper-parameter recursion. -/
def RootInduction.diagram (E : RootInduction ρ σ S M) (A : InducedDiagram E) :
    StandardDiagram ρ σ S M E.Row E.lifts.inducedElliptic where
  H i := (A i).H
  η i := (A i).η
  T i := (A i).T
  restrict i := (A i).restrict
  tower := E.tower
  node := E.entry
  leviIndex := E.lifts.leviIndex
  ambientIndex := E.lifts.ambientIndex
  levi_ne := E.elliptic
  ambient_ne q := q.property

/-- Every reachable subsystem has a root datum on the common lattices
with the induced action and the indicated Levi. -/
def InducedDiagramStatement {D : BasedDatum.{a,b,c}} {Γ : Type*} [Group Γ] [Finite Γ]
    {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} (E : RootInduction ρ σ S M) : Prop :=
  Nonempty (InducedDiagram E)

end Langlands.Endoscopy.Weighted
