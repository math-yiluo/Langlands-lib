import Langlands.Endoscopy.ECR.NegativeExchange
import Langlands.Representation.Aubert.General.NormalizedFrobeniusAdjunction
import Langlands.Representation.Smooth.ClassPredicateCount

/-! # From a projected Jacquet word to a parabolic embedding -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR.NegativePacking
open Aubert.General SmoothRep SmoothRep.IrreducibleGrothendieckProof VirtualRepresentation
universe g r w

namespace JacquetProjection

/-- The quotient cut out by the ordered GL data. The linear map `read`
restores the fixed GL factors to the multiplicities of the residual labels. -/
structure Data {G : LocalGroup.{g}} [NonarchimedeanGroup G.X] {W : Type w}
    (π : G.Irr.{g,max g r}) (word : W →₀ ℕ) (z : W)
    (D : SmoothRep.{0,g,max g r} ℂ G.X) where
  P : Subgroup G.X
  M : Subgroup G.X
  U : Subgroup G.X
  split : IsSemidirectDecomposition P M U
  closed : IsClosed (U : Set G.X)
  modulus : IsUnimodularModulus U closed
  Q : FiniteLengthObject.{0,g,max g r} ℂ M
  proj : ((jacquetFunctor split closed).obj (G.model π)).representation.IntertwiningMap Q.val.representation
  onto : Function.Surjective proj
  read : (W →₀ ℕ) →ₗ[ℕ] IrreducibleLattice.{0,g,max g r} ℂ M
  factors : compositionFactors Q = read word
  τ : SmoothRep.{0,g,max g r} ℂ M
  simple : τ.IsIrreducible
  last : read (Finsupp.single z 1) = generator (irreducibleIsoClass τ simple)
  stages : ((normalizedInductionFunctor split closed).obj τ).representation.Equiv D.representation

end JacquetProjection

/-- If the projected Jacquet module has just the given constituent, with
arbitrary positive multiplicity, the irreducible embeds in its induction. -/
def JacquetProjectionStatement : Prop :=
  ∀ {G : LocalGroup.{g}} [NonarchimedeanGroup G.X] {W : Type w}
    (π : G.Irr.{g,max g r}) (word : W →₀ ℕ) (z : W) (D : SmoothRep.{0,g,max g r} ℂ G.X),
    JacquetProjection.Data π word z D → ∀ n : ℕ, 0 < n → word = Finsupp.single z n → Occurs π D

#check JacquetProjectionStatement
end Langlands.Endoscopy.CoTempered
