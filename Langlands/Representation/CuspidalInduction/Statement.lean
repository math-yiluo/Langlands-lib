import Langlands.Representation.Induction.OpenAdjunction
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.Irreducible

/-! The inducing map and the orbit in Theorem 1.1.
The depth parameter in K is strict. The point stabilizer is the entire stabilizer.
The field, group scheme, filtration and cuspidality are specified by the application. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] {X : Type v}
  {V : Type w} [AddCommGroup V] [Module κ V]

def Occurs (π : Representation κ G V) (H : Subgroup G) : Prop :=
  ∃ v : V, v ≠ 0 ∧ v ∈ fixedVectors π H

def depths (π : Representation κ G V) (K : X → ℝ≥0 → Subgroup G) : Set ℝ≥0 :=
  {s | ∃ x, Occurs π (K x s)}

def depth (π : Representation κ G V) (K : X → ℝ≥0 → Subgroup G) : ℝ≥0 :=
  sInf (depths π K)

variable (π : Representation κ G V)

def inclusion (H : Subgroup G) (W : Subrepresentation (π.comp H.subtype)) :
    W.toRepresentation.IntertwiningMap (π.comp H.subtype) where
  toLinearMap := W.toSubmodule.subtype
  isIntertwining' _ := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

def inducedInclusion (H : Subgroup G) (hH : IsOpen (H : Set G))
    (W : Subrepresentation (π.comp H.subtype)) :
    (Induction.compactInduced H W.toRepresentation).IntertwiningMap π :=
  Induction.cosetSum H hH π W.toRepresentation (inclusion π H W)

variable [MulAction G X]

/-- The action on a pair is by moving the point and translating its actual subspace. -/
def orbitOf (x : X) (U : Submodule κ V) : Set (X × Submodule κ V) :=
  {p | ∃ g : G, g • x = p.1 ∧ U.map (π g) = p.2}

/-- A precise orbit witness, with openness, occurrence, and the inclusion map retained. -/
def Realizes (K : X → ℝ≥0 → Subgroup G) (O : Set (X × Submodule κ V)) : Prop :=
  IsLeast (depths π K) (depth π K) ∧
  ∃ x : X, let H := MulAction.stabilizer G x
           ∃ (hH : IsOpen (H : Set G)) (W : Subrepresentation (π.comp H.subtype)),
             W.toSubmodule ≠ ⊥ ∧ W.toSubmodule ≤ fixedVectors π (K x (depth π K)) ∧
             FiniteDimensional κ W.toSubmodule ∧ IsSmooth W.toRepresentation ∧
             W.toRepresentation.IsIrreducible ∧
             Function.Bijective (inducedInclusion π H hH W) ∧ O = orbitOf π x W.toSubmodule

variable {π}
def transport {V' : Type z} [AddCommGroup V'] [Module κ V']
    {π' : Representation κ G V'} (a : Representation.Equiv π π')
    (O : Set (X × Submodule κ V)) : Set (X × Submodule κ V') :=
  (fun p => (p.1, p.2.map a.toLinearEquiv.toLinearMap)) '' O

/-- Once the rational inputs are fixed, a natural choice requires one simultaneous
assignment, respected by every equivariant linear isomorphism. -/
def NaturalChoice (K : X → ℝ≥0 → Subgroup G)
    (P : Langlands.SmoothRep.{uk,u,w} κ G → Prop) : Prop :=
  ∃ O : ∀ A : Langlands.SmoothRep.{uk,u,w} κ G, P A → Set (X × Submodule κ A),
    (∀ A h, Realizes A.representation K (O A h)) ∧
    ∀ A B h k (a : Representation.Equiv A.representation B.representation),
      transport a (O A h) = O B k
end CuspidalInduction
