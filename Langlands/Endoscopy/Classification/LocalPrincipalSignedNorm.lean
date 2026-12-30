import Langlands.Endoscopy.Classification.LocalPrincipalNormIncidence
import Langlands.Endoscopy.SimultaneousTransfer.MatrixChamber
import Langlands.Endoscopy.Classical.SignedChamber

/-! # Comparing chambers of paired torus coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer ClassicalTits
open scoped PointInstances
universe u v r

section
variable {k : Kind} {n : ℕ}

/-- Block weights on paired coordinates, including a possible fixed middle position. -/
structure PairedWeights (B : BlockShape (k.dim n)) (b : ℤ) where
  w : Fin B.length → ℤ
  anti : StrictAnti w
  bound : ∀ i, -b ≤ w i ∧ w i ≤ b
  later : ∀ i, -b < w i → ∃ j, i < j
  earlier : ∀ i, w i < b → ∃ j, j < i
  rev : ∀ i, w (B.coordinateBlock i.rev) = -w (B.coordinateBlock i)

/-- The two diagonal entries of a pair are inverse. -/
structure PairedDiagonal (k : Kind) (n : ℕ) (K : Type v) [NormedField K] where
  d : Coord k n → Kˣ
  rev : ∀ i, d i.rev = (d i)⁻¹
  middle : ∀ i, i.rev = i → ‖(d i : K)‖ = 1

variable {F : Type u} [Field F] [TopologicalSpace F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {α : G ≅ G} {β : M ≅ M} {L : LeviCoordinates α β}
  {B : BlockShape (k.dim n)} {K : Type v} [NormedField K]

/-- In the given coordinates the ambient value has the displayed diagonal up to ordering. -/
def PairedDiagonal.displays (d : PairedDiagonal k n K) (A : L.WeightMatrices B K Unit)
    (p : rationalPoints (geometricGroup G)) : Prop :=
  ∃ σ : Equiv.Perm (Coord k n),
    (A.value () p).val = Matrix.diagonal (fun i => (d.d (σ i) : K))

/-- A geometric representative in the Levi with the specified ordering of the diagonal.
There are no bounds on the sizes of its entries. -/
def PairedDiagonal.lifts (d : PairedDiagonal k n K) (A : L.WeightMatrices B K Unit)
    (p : rationalPoints (geometricGroup G)) (s : Signed n) : Prop :=
  ∃ x m, (rationalTwist (geometricTwist α)).conj x p = L.geometricInclusion m ∧
    (A.value () (L.geometricInclusion m)).val =
      Matrix.diagonal (fun i => (d.d (row k s i) : K))
end

/-- Signed assignments compare the two chambers on the ambient norm tori.
The same weights compare diagonal membership in a fixed pair of Levis. -/
def SignedNormChambersStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] {K : Type v} [NormedField K]
    {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : M ≅ M} (N : NormData α (Iso.refl H)) {L : LeviCoordinates α β}
    {J : Type r} {U : J → GroupScheme (Spec (CommRingCat.of F))} [∀ j, IsAffine (U j).X.left]
    {Q : ∀ j, LeviCoordinates (Iso.refl H) (Iso.refl (U j))}
    {n : ℕ} {k l : Kind} {B : BlockShape (k.dim n)} {D : BlockShape (l.dim n)}
    (A : L.WeightMatrices B K Unit) (C : ∀ j, (Q j).WeightMatrices D K Unit)
    (π : Kˣ) (b : ℤ) (W : PairedWeights (k := k) (n := n) B b)
    (V : PairedWeights (k := l) (n := n) D b),
    k ≠ .linear → l ≠ .linear → ‖(π : K)‖ < 1 → 0 ≤ b →
    (∀ i, W.w (B.coordinateBlock (left k i)) = V.w (D.coordinateBlock (left l i))) →
    let X := A.chamber π W.w
    let Y := fun j => (C j).chamber π V.w
    (∀ j m y (d : PairedDiagonal k n K) (e : PairedDiagonal l n K),
      (A.value () (L.geometricInclusion m)).val = Matrix.diagonal (fun i => (d.d i : K)) →
      ((C j).value () ((Q j).geometricInclusion y)).val = Matrix.diagonal (fun i => (e.d i : K)) →
      (∀ i, ‖(d.d (left k i) : K)‖ = ‖(e.d (left l i) : K)‖) →
      (m ∈ X ↔ y ∈ Y j)) ∧
    ((∀ i j, i ≠ j → ∃ g : GeneralLinear (l.dim n) K,
      (∀ q, (C j).value () q = g⁻¹ * (C i).value () q * g) ∧
      ∀ x y, ((C i).rep () x)⁻¹ * (g * (C j).rep () y) ∉ D.leviSubgroup K) →
      ∀ i j q, (Q i).enters (Y i) q → (Q j).enters (Y j) q → i = j) ∧
    ((∀ t, let p := N.chart.sourceT t * N.chart.e
           let q := N.chart.targetT (N.chart.ξPoints t) * N.chart.e'
           ∃ (d : PairedDiagonal k n K) (e : PairedDiagonal l n K),
             d.displays A p ∧ (∀ j, e.displays (C j) q) ∧
             (∀ i, ‖(d.d (left k i) : K)‖ = ‖(e.d (left l i) : K)‖) ∧
             (∀ s, d.lifts A p s) ∧
             ∀ s : Signed n, (∃ j, e.lifts (C j) q s) ∨
               ((∃ i, V.w (D.coordinateBlock (left l i)) = 0) ∧
                 ∀ v : Signed n, v.flips.card % 2 ≠ s.flips.card % 2 → ∃ j, e.lifts (C j) q v)) →
      NormChambers N (L.enters X) (fun j => (Q j).enters (Y j)))

end Langlands.Endoscopy.Classification.PrincipalCuts
