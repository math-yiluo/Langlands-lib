import Langlands.Stabilization.Local.Archimedean.TraceMatrix
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Finite combinations and stable projection of spectral expansions -/
noncomputable section
open MeasureTheory
namespace Langlands.Stabilization.Local.Archimedean
namespace TraceSpaces
variable {F T : Type} (U : TraceSpaces F)

/-- A finite family of incoming expansions on auxiliary test spaces,
with individual control comparisons and character matrices. -/
structure Piece (P : TraceControl T) where
  A : Type
  Q : TraceControl A
  change : T → A
  control : P.Controls Q change
  S : TraceSpaces F
  M : S.Matrix U
  coeff : A → S.Coeff
  rapid : ∀ i, Q.Rapid (fun a => coeff a i)
  products : ∀ a, M.Products (coeff (change a))

namespace Piece
variable {U} {P : TraceControl T} (B : U.Piece P)

def out (a : T) := B.M.push (B.coeff (B.change a))

def Expands (J : T → F → ℂ) : Prop := ∀ a, B.S.Represents (B.coeff (B.change a)) (J a)

end Piece

/-- Restrict the spectral indices and use representatives of the new tests. -/
def restrict {G : Type} (s : Set U.I) (r : G → F) : TraceSpaces G where
  I := s
  X := fun i => U.X i.val
  μ := fun i => U.μ i.val
  χ := fun g i => U.χ (r g) i.val

end TraceSpaces

/-- Assembly over a common family of affine indices, and removal of the
unstable columns on passing to the stable projection. -/
def TraceCombinationStatement : Prop :=
  TraceEstimatesStatement.{0,0,0,0} → TraceMatrixStatement →
  ∀ {F T : Type} (P : TraceControl T) (U : TraceSpaces F), U.FiniteSupport →
    (∀ {B : Type} [Fintype B] (piece : B → U.Piece P) (c : B → ℂ) (J : B → T → F → ℂ),
      (∀ b, (piece b).Expands (J b)) →
      let v := fun a : T => ∑ b, c b • (piece b).out a
      (∀ j, P.Rapid (fun a => v a j)) ∧
      ∀ a, U.Represents (v a) (fun f => ∑ b, c b * J b a f)) ∧
    (∀ {G : Type} (s : Set U.I) (proj : F → G) (r : G → F),
      (∀ g, proj (r g) = g) →
      (∀ g j, j ∉ s → U.χ (r g) j = 0) →
      ∀ (v : T → U.Coeff) (J : T → G → ℂ),
      (∀ j, P.Rapid (fun a => v a j)) →
      (∀ a, U.Represents (v a) (J a ∘ proj)) →
      (∀ j : s, P.Rapid (fun a => v a j.val)) ∧
      ∀ a, (U.restrict s r).Represents (fun j => v a j.val) (J a))

end Langlands.Stabilization.Local.Archimedean
