import Langlands.Endoscopy.Weighted.DiagramTorus

/-! # Root and coroot scales of a twisted centralizer diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

/-- The four rows of the coroot matching. In the last row the ambient
root used to describe the orbit is a type 2 summand of the type 3 root. -/
inductive DiagramRootCase
  | typeOne
  | typeTwoPlus
  | typeTwoMinus
  | typeThree

namespace DiagramRootCase

def firstCorootFactor : DiagramRootCase → ℕ
  | .typeThree => 2
  | _ => 1

def secondRootFactor : DiagramRootCase → ℕ
  | .typeTwoMinus => 2
  | _ => 1

def normFactor : DiagramRootCase → ℕ
  | .typeTwoPlus => 2
  | _ => 1

end DiagramRootCase

variable {D D' E A B : BasedDatum.{0,0,0}}

/-- Torus maps in the integral isogeny chain. `E` is the simply
connected cover of the derived group of the ambient barred group. -/
structure DiagramTorusMaps (D D' E A B : BasedDatum.{0,0,0}) where
  θ : D.datum.Aut
  n : ℕ
  π : D.Y →+ D'.Y
  quotient : DiagramTorusQuotient D D' θ n π
  f : E.Y →+ D.Y
  fixed : ∀ y, diagramTwist (D := D) θ (f y) = f y
  e₁ : A.Y →+ D'.Y
  e₂ : B.Y →+ E.Y
  inj_f : Function.Injective f
  inj₁ : Function.Injective e₁
  inj₂ : Function.Injective e₂

/-- Evaluation of the sum of the roots in a twist orbit. -/
def diagramRootSum (θ : D.datum.Aut) (d : ℕ) (α : D.I) (x : D.Y) : ℤ :=
  ∑ l ∈ Finset.range d, D.datum.toLinearMap (D.datum.root α)
    ((diagramTwist (D := D) θ ^ l) x)

/-- Ambient root descriptions for the two semisimple summands. -/
structure DiagramRootTable (T : DiagramTorusMaps D D' E A B) where
  matchRoot : A.I ≃ B.I
  based : matchRoot '' A.simple = B.simple
  ambient : A.I → D.I
  row : A.I → DiagramRootCase
  d : A.I → ℕ
  positive : ∀ i, 0 < d i
  divides : ∀ i, d i ∣ T.n
  even : ∀ i, row i ≠ .typeOne → 2 ∣ d i
  firstCoroot : ∀ i, T.e₁ (A.datum.coroot i) =
    (row i).firstCorootFactor • T.π (D.datum.coroot (ambient i))
  secondCoroot : ∀ i, T.f (T.e₂ (B.datum.coroot (matchRoot i))) =
    ((row i).firstCorootFactor * (row i).normFactor) •
      diagramNorm (D := D) T.θ (d i) (D.datum.coroot (ambient i))
  firstRoot : ∀ i x y, T.π x = T.e₁ y →
    A.datum.toLinearMap (A.datum.root i) y =
      ((row i).secondRootFactor * (row i).normFactor) •
        diagramRootSum (D := D) T.θ (d i) (ambient i) x
  secondRoot : ∀ i y, B.datum.toLinearMap (B.datum.root (matchRoot i)) y =
    (row i).secondRootFactor • D.datum.toLinearMap (D.datum.root (ambient i)) (T.f (T.e₂ y))

/-- Multiplier for the integral map, reciprocal to the scale for `j_*`. -/
def DiagramRootTable.multiplier {T : DiagramTorusMaps D D' E A B}
    (P : DiagramRootTable T) (i : A.I) : ℕ :=
  (P.row i).normFactor * P.d i

/-- Image of a coroot and comparison of the integer Cartan pairings. -/
def DiagramRootScaleStatement : Prop :=
  ∀ {D D' E A B : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)
    (P : DiagramRootTable T) (i : A.I),
    0 < P.multiplier i ∧
    (∀ p, Nat.Coprime p T.n → Nat.Coprime p (P.multiplier i)) ∧
    T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot i)))) =
      P.multiplier i • T.e₁ (A.datum.coroot i) ∧
    ∀ j, P.multiplier j • A.datum.toLinearMap (A.datum.root i) (A.datum.coroot j) =
      P.multiplier i • B.datum.toLinearMap (B.datum.root (P.matchRoot i))
        (B.datum.coroot (P.matchRoot j))

end Langlands.Endoscopy.Weighted
