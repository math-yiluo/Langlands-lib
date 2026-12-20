import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDual
import Langlands.Endoscopy.GenericIntertwining.LiftScalar
import Langlands.Endoscopy.GenericIntertwining.LeviDeterminant
import Langlands.VirtualRepresentation.ExactDeterminant

/-! # The scalar comparison on archimedean Weil representations -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open VirtualRepresentation LiftScalar

universe i r t x

namespace ArchimedeanLift

variable (G : Type) [Group G] [TopologicalSpace G]

abbrev Continuous (G : Type) [Group G] [TopologicalSpace G] :=
  FiniteRepresentation.ContinuousObjects.{0,0} G

abbrev predicate : FiniteRepresentation.{0,0,0} ℂ G → Prop := fun V => V.IsContinuous

abbrev Virtual := ExactGrothendieckGroup (predicate G)

variable {G}

def ofRep (V : Continuous G) : Virtual G :=
  ExactGrothendieckGroup.ofRepresentation (predicate G) V

/-- The three rank-one possibilities for reduced roots over the reals. -/
inductive RealRoot where
  | split
  | restriction
  | unitary

/-- Over the complex numbers only split rank one occurs. -/
def complexRank : RankOne (Virtual ComplexWeil) :=
  .sl (ofRep ComplexCharacterData.trivial.representation) 1

/-- The component character has class `Ind 1 - 1`. In the unitary case
it occurs twice alongside one trivial class. -/
def RealRoot.rank (a : ℝˣ) (c : NNReal) (hc : 0 < c) : RealRoot → RankOne (Virtual RealWeil)
  | .split => .sl (ofRep RealCharacterData.trivial.representation) 1
  | .restriction => .sl (ofRep ComplexCharacterData.trivial.realInducedRepresentation)
      (complexRealLambda a c hc)
  | .unitary =>
    let t := ofRep RealCharacterData.trivial.representation
    let p := ofRep ComplexCharacterData.trivial.realInducedRepresentation
    .su t (p - t) 1 (complexRealLambda a c hc)

variable (I : Type i) (R : Type r) (T : Type t) (X : Type x)
  [AddCommGroup I] [DecidableEq I] [AddCommGroup R] [DecidableEq R]
  [AddCommGroup T] [AddCommGroup X]

/-- The geometric inputs at a fixed lift of `-1`. The representations `V` and
`pinned` describe the parameter and the pinned Weil action on each weight space. -/
structure Action (w : G) where
  dual : Path I
  reduced : Path R
  V : I → Continuous G
  opposite : ∀ β ∈ dual.returning,
    Nonempty (FiniteRepresentation.Equiv (FiniteRepresentation.dual (V β).val) (V (-β)).val)
  embed : X →+ T
  inj : Function.Injective embed
  x : X
  coroots : Finset T
  lift : embed x = ∑ α ∈ coroots, α
  restrict : T → I
  maps : ∀ α ∈ coroots, restrict α ∈ dual.returning
  weight : I → X
  weights : ∀ β ∈ dual.returning,
    embed (weight β) = ∑ α ∈ coroots.filter (fun α => restrict α = β), α
  torus : T →+ Additive ℂˣ
  pinned : I → Continuous G
  levi : ∀ β ∈ dual.returning,
    LeviPart ((V β).val.representation w) ((pinned β).val.representation w) torus
      (coroots.filter (fun α => restrict α = β))

variable {I R T X} {w : G} (A : Action I R T X w)

/-- A common refinement in the exact representation group of the two
indexings of the pinned action. -/
def Action.Refines (rank : R → RankOne (Virtual G)) : Prop :=
  ∃ piece : I → R → Virtual G,
    (∀ β ∈ A.dual.returning, ofRep (A.pinned β) = ∑ b ∈ A.reduced.returning, piece β b) ∧
    (∀ b ∈ A.reduced.returning, (rank b).pinned = ∑ β ∈ A.dual.returning, piece β b)

/-- The product identity for the explicit epsilon and rank-one multipliers. -/
def Action.Scalar (eps : I → ℂˣ) (rank : R → RankOne (Virtual G)) : Prop :=
  let F : Factors I R (Virtual G) := ⟨A.dual, A.reduced, eps, rank⟩
  F.first * F.second = F.direct * (A.torus (A.embed A.x)).toMul

end ArchimedeanLift

open ArchimedeanLift

/-- Complete the presentations on the negatives of the returning weights by
duality and compare the three scalar factors simultaneously for every scale. -/
def ArchimedeanScalarStatement : Prop :=
  ∀ {I : Type i} {R : Type r} {T : Type t} {X : Type x}
    [AddCommGroup I] [DecidableEq I] [AddCommGroup R] [DecidableEq R]
    [AddCommGroup T] [AddCommGroup X],
  (∀ (A : Action I R T X (-1 : ComplexWeil)) (P : ∀ β, ComplexPresentation (A.V β)),
    A.Refines (fun _ => complexRank) →
    ∃ Q : ∀ β, ComplexPresentation (A.V β),
      (∀ β, -β ∉ A.dual.returning → Q β = P β) ∧
      (∀ β ∈ A.dual.returning, (Q (-β)).blocks = (P β).blocks.map ComplexCharacterData.inverse) ∧
      ∀ (a : ℂˣ) (c : NNReal) (hc : 0 < c), (c : ℝ) = ‖(a : ℂ)‖ →
      A.Scalar (fun β => (Q β).epsilon a c hc (1/2)) (fun _ => complexRank)) ∧
  (∀ (A : Action I R T X RealWeil.j) (P : ∀ β, RealPresentation (A.V β)) (root : R → RealRoot),
    (∀ b ∈ A.reduced.returning, root (-b) = root b) →
    A.Refines (fun b => (root b).rank 1 1 one_pos) →
    ∃ Q : ∀ β, RealPresentation (A.V β),
      (∀ β, -β ∉ A.dual.returning → Q β = P β) ∧
      (∀ β ∈ A.dual.returning, (Q (-β)).blocks = (P β).blocks.map dualRealBlock) ∧
      ∀ (a : ℝˣ) (c : NNReal) (hc : 0 < c), (c : ℝ) ^ 2 = |(a : ℝ)| →
      A.Scalar (fun β => (Q β).epsilon a c hc (1/2)) (fun b => (root b).rank a c hc))

end Langlands.Endoscopy.GenericIntertwining
