import Langlands.Endoscopy.CoTempered.SortedRefinement
import Langlands.Endoscopy.CoTempered.CompactTests
import Langlands.Representation.Aubert.General.InductionCarrierTransport

/-! # Changing the inducing coordinates of the sorted operator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Induction.BinaryTensor GenericIntertwining Aubert.General

universe u g r i o t
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Series
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,r,0} ℂ K)
  {Q : Parabolic G}

/-- Read the representation at zero on the specified copy of the same Levi. -/
def atParabolic (h : A.D = Q) : SmoothRep.{0,g,r} ℂ Q.M := h ▸ A.twisted 0

def atParabolicEquiv (h : A.D = Q) {π : SmoothRep.{0,g,r} ℂ Q.M}
    (e : (A.atParabolic h).representation.Equiv π.representation) :
    (A.induced 0).act.Equiv (Q.ind π.representation) := by
  subst Q
  exact normalizedInductionEquivOfEquiv A.D.split A.D.closed
    (A := A.twisted 0) (B := π) e

variable (w : Lift A.D A.D)
  {N : Type g} [Group N] [TopologicalSpace N] {P : ParabolicModel G N}
  {V : Type t} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ N V} {v : P.Lift}
  (L : LeviCoordinates (A.family 0) (A.modelLift w) σ v) (B : ParabolicModel.Operator σ v)

/-- Comparison on the compact subgroup suffices for the maximal map at zero. -/
theorem normalized_of_compact
    (F : (A.induced 0).act.IntertwiningMap ((A.translate w).induced 0).act)
    (h : ∀ f (k : K), L.value ((F f).1.1 k.val) = (B.normalized (L.source f)).1.1 k.val) :
    F = A.normalized w L B := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply (A.translate w).restrict_injective 0
  funext k
  apply L.value.injective
  refine (h f k).trans ?_
  exact (congrArg (fun z => z.1.1 k.val) (A.apply_normalized w L B f).symm).trans
    (A.eval_target w L (A.normalized w L B f) k.val)

end Series

namespace SortedModel.Refined
variable {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G]
  [SecondCountableTopology X.G] {A : SortedModel X} {Q : Parabolic X.G}
  (C : A.Refined Q) {U : OpenSubgroup X.G}
  (P₂ : Series.{g,max g r,0} ℂ U) (w₂ : Lift P₂.D P₂.D)

/-- Levi-level identifications for the two fine inductions. The right
side is induced in stages into the Weyl translate in product coordinates. -/
structure Charts where
  w : A.P.Lift
  same : P₂.D = C.F
  source : (P₂.atParabolic same).representation.Equiv C.π.representation
  π' : SmoothRep.{0,g,max g r} ℂ C.S.M
  translated : ((P₂.translate w₂).atParabolic same).representation.Equiv π'.representation
  large : (C.S.inside π').representation.Equiv
    (((external A.ρ A.Y.representation).comp w.act.symm.toMonoidHom).comp C.e.toMonoidHom)
  extension : Representation.Equiv
    ((external A.ρ A.Y.representation).comp w.act.symm.toMonoidHom)
    (external A.ρ A.Y.representation)

namespace Charts
variable {C P₂ w₂} (Z : Charts C P₂ w₂)

def fine : (P₂.induced 0).act.Equiv (C.F.ind C.π.representation) :=
  P₂.atParabolicEquiv Z.same Z.source

def target : ((P₂.translate w₂).induced 0).act.Equiv
    (A.P.ind ((external A.ρ A.Y.representation).comp Z.w.act.symm.toMonoidHom)) :=
  ((P₂.translate w₂).atParabolicEquiv Z.same (π := Z.π') Z.translated).trans
    ((C.S.expand Z.π').trans (changeValues Q C.model Z.large))

variable (R : (P₂.induced 0).act.IntertwiningMap ((P₂.translate w₂).induced 0).act)

/-- Transport the actual sorted arrow at the marked point. -/
def operator : ParabolicModel.Operator (external A.ρ A.Y.representation) Z.w where
  normalized := Z.target.toIntertwiningMap.comp
    (R.comp (Z.fine.symm.toIntertwiningMap.comp C.source.toIntertwiningMap))
  extension := Z.extension

/-- A factorization on the coarse induction determines the decomposition
with exactly the transported arrow. -/
structure Factors where
  mid : A.Y.representation.IntertwiningMap A.Y.representation
  pieces : List A.Piece
  factor : ∀ f, (Z.operator R).selfMap f =
    pieces.foldr (fun p v => p.action v) (A.residualMap mid f)

def decomposition (d : Z.Factors R) : A.Decomposition :=
  ⟨Z.w, Z.operator R, d.mid, d.pieces, d.factor⟩

theorem topZero (d : Z.Factors R) (f) :
    Z.target (R (Z.fine.symm (C.source f))) = (Z.decomposition R d).op.normalized f := rfl

end Charts
end SortedModel.Refined
end Langlands.Endoscopy.CoTempered.MainDiagram
