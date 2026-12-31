import Langlands.Endoscopy.Classification.LocalPrincipalSignedNorm
import Langlands.Endoscopy.Classification.LocalPrincipalSigns
import Langlands.Endoscopy.TwistedAubert.CutRows
import Langlands.Endoscopy.TwistedAubert.PinnedRay
import Langlands.Group.GL.BlockShapeLabels

/-! # Weights of the principal ray on a symmetric cut -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GeneralLinear TwistedAubert ClassicalTits Aubert.ActualCutComplex

/-- Exponents of the block scalars in the pinned GL ray. -/
def cutWeight {N : ℕ} (B : BlockShape N) (i : Fin B.length) : ℤ :=
  (B.length : ℤ) - 1 - 2 * i.val

/-- Retain the weights on the first half, negate them on reflected
coordinates and assign weight zero to a possible fixed coordinate. -/
def pairedProfile {n : ℕ} (l : Kind) (v : Fin n → ℤ) (i : Coord l n) : ℤ :=
  if h : i.val < n then v ⟨i.val, h⟩
  else if h' : i.rev.val < n then -v ⟨i.rev.val, h'⟩ else 0

/-- The pinned ray has admissible chamber weights. For positive degree a
middle cut is equivalent to absence of a weight-zero block. The same left
weights define a chamber on the paired target, including a change of parity
of the dimension. -/
def CutWeightsStatement : Prop :=
  ∀ {n : ℕ} (k : Kind) (s : Cuts (k.dim n)), reflect s = s →
    let B := shape s
    let b : ℤ := ↑(B.length - 1)
    0 ≤ b ∧
    ∃ W : PairedWeights (k := k) (n := n) B b,
      W.w = cutWeight B ∧
      (middle s ↔ 0 < k.dim n ∧ ∀ j, W.w j ≠ 0) ∧
      (k ≠ .linear →
        let v := fun i : Fin n => W.w (B.coordinateBlock (left k i))
        (∀ i, 0 ≤ v i) ∧
        ∀ l : Kind, l ≠ .linear →
          let f := pairedProfile l v
          let D := BlockShape.ofLabels f
          ∃ V : PairedWeights (k := l) (n := n) D b,
            (∀ i, V.w (D.coordinateBlock i) = f i) ∧
            ∀ i, W.w (B.coordinateBlock (left k i)) = V.w (D.coordinateBlock (left l i)))

end Langlands.Endoscopy.Classification.PrincipalCuts
