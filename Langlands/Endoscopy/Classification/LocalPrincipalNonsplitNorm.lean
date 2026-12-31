import Langlands.Endoscopy.Classification.LocalPrincipalNormIncidence
import Langlands.Endoscopy.SimultaneousTransfer.MatrixChamber

/-! # Principal chamber obstruction for a nonsplit even middle cut -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer
open scoped PointInstances
universe u v r

/-- Isometries for the form with Gram matrix one on the antidiagonal. -/
def PreservesPairing {n : ℕ} {K : Type v} [Field K] (x : GeneralLinear n K) : Prop :=
  ∀ i j : Fin n, x⁻¹ i j = x j.rev i.rev

/-- A special orthogonal realization over the splitting field, together with
one norm-preserving field action inducing an outer change of basis on rational points. -/
structure NonsplitCoordinates {F : Type u} [Field F] [TopologicalSpace F]
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffine H.X.left] [IsAffineHom H.X.hom]
    (n : ℕ) (K : Type v) [NormedField K] where
  rep : rationalPoints (geometricGroup H) →* GeneralLinear n K
  orth : ∀ x, PreservesPairing (rep x)
  special : ∀ x, (rep x).val.det = 1
  f : K →+* K
  norm : ∀ z, ‖f z‖ = ‖z‖
  change : GeneralLinear n K
  isometry : PreservesPairing change
  outer : change.val.det ≠ 1
  descends : ∀ δ : rationalPoints H,
    let y := rep (baseChangeBasePoint (toAlgebraicClosure F) H δ)
    y * change = change * Matrix.GeneralLinearGroup.map f y

/-- With no zero block, the block Levi contains no isometry of determinant
other than one. Nonsplit descent rules out entry at a matching rational class
when the target label type is empty. -/
def NonsplitNormChambersStatement : Prop :=
  ∀ {n : ℕ} {K : Type v} [NormedField K] (B : BlockShape n) (w : Fin B.length → ℤ),
    (∀ i, w i ≠ 0) → (∀ i : Fin n, w (B.coordinateBlock i.rev) = -w (B.coordinateBlock i)) →
    (∀ g : GeneralLinear n K, PreservesPairing g → g.val.det ≠ 1 → g ∉ B.leviSubgroup K) ∧
    ∀ {F : Type u} [Field F] [TopologicalSpace F]
      {G H M : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left]
      [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
      {α : G ≅ G} {β : M ≅ M} (N : NormData α (Iso.refl H)) {L : LeviCoordinates α β}
      (A : L.WeightMatrices B K Unit) (C : NonsplitCoordinates H n K)
      {I : Type r} [IsEmpty I] (T : I → rationalPoints (geometricGroup H) → Prop)
      (π : Kˣ) (b : ℤ),
      ‖(π : K)‖ < 1 → 0 ≤ b → StrictAnti w → (∀ i, -b ≤ w i ∧ w i ≤ b) →
      (∀ i, -b < w i → ∃ j, i < j) → (∀ i, w i < b → ∃ j, j < i) →
      (∀ t, let p := N.chart.sourceT t * N.chart.e
             let q := N.chart.targetT (N.chart.ξPoints t) * N.chart.e'
             ∃ d e : Fin n → Kˣ,
               (A.value () p).val = Matrix.diagonal (fun i => (d i : K)) ∧
               (C.rep q).val = Matrix.diagonal (fun i => (e i : K)) ∧
               (∀ i : Fin n, e i.rev = (e i)⁻¹) ∧
               ∀ i, ∃ j, ‖(e i : K)‖ = ‖(d j : K)‖) →
      NormChambers N (L.enters (A.chamber π w)) T

end Langlands.Endoscopy.Classification.PrincipalCuts
