import Langlands.Endoscopy.Classification.LocalPrincipalPairedNorm
import Langlands.Endoscopy.Classification.LocalPrincipalCutWeights
import Langlands.Endoscopy.Classical.TitsEvenGeometry
import Langlands.Endoscopy.Classical.TitsCompatibility

/-! # The two orderings of a split even middle cut -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GeneralLinear TwistedAubert ClassicalTits SelfDualBlocks
open EvenOrthogonal.MatrixModel (mid mid')
universe u v

/-- The second label interchanges the last pair in even orthogonal coordinates. -/
def weylOrder : (l : Kind) → (n : ℕ) → Bool → Equiv.Perm (Coord l n)
  | .even, m + 1, true => Equiv.swap (mid m) (mid' m)
  | _, _, _ => 1

/-- Permutation matrix from ordered coordinates to the standard basis. -/
def weylBasis (K : Type v) [Field K] (l : Kind) (n : ℕ) (t : Bool) : GeneralLinear (l.dim n) K :=
  monomial (weylOrder l n t) (fun _ => 1)

/-- Matching paired weights with the middle-cut criterion of `CutWeightsStatement`
give the orientations and changes of basis used by `PairedNormStatement`. -/
def WeylOrientationsStatement : Prop :=
  ∀ {Q : Type u} (G : Index Q) (s : Cuts G.degree) {l : Kind} {n : ℕ}
    {B : BlockShape (l.dual.dim n)} {D : BlockShape (l.dim n)} {b : ℤ}
    (W : PairedWeights (k := l.dual) (n := n) B b) (V : PairedWeights (k := l) (n := n) D b),
    (weyl G s).Nonempty →
    ((l = .odd ∧ G = .oddSO n) ∨ (l = .symplectic ∧ G = .sp n) ∨
      (l = .even ∧ ∃ η h, G = .evenO n η h)) →
    (middle s ↔ 0 < l.dual.dim n ∧ ∀ i, W.w i ≠ 0) →
    (∀ i, W.w (B.coordinateBlock (left l.dual i)) = V.w (D.coordinateBlock (left l i))) →
    let J := ↥(weyl G s)
    let τ := fun j : J => weylOrder l n j.val
    Orientations V τ ∧
    ∀ (K : Type v) [Field K] [CharZero K],
      let g := fun j : J => weylBasis K l n j.val
      (∀ (j : J) (x : GeneralLinear (l.dim n) K),
        (ordinaryMatrices n K l ((g j)⁻¹ * x * g j) ↔ ordinaryMatrices n K l x) ∧
        ∀ a : Coord l n → K, x.val = Matrix.diagonal a →
          ((g j)⁻¹ * x * g j).val = Matrix.diagonal (fun i => a (τ j i))) ∧
      ∀ i j : J, i ≠ j → PreservesPairing ((g i)⁻¹ * g j) ∧ ((g i)⁻¹ * g j).val.det ≠ 1

end Langlands.Endoscopy.Classification.PrincipalCuts
