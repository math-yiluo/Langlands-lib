import Langlands.Endoscopy.Classification.LocalPrincipalMonomialLifts
import Langlands.Endoscopy.Classification.LocalPrincipalOrdinaryLifts

/-! # Principal comparison in paired matrix coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer ClassicalTits
open scoped PointInstances
universe u v r

/-- The ordinary labels include the standard ordering. An opposite
ordering is required for an even orthogonal group of positive rank with
no zero weight on the left. The empty family is treated separately. -/
structure Orientations {l : Kind} {n : ℕ} {D : BlockShape (l.dim n)} {b : ℤ}
    (V : PairedWeights (k := l) (n := n) D b) {J : Type r}
    (τ : J → Equiv.Perm (Coord l n)) : Prop where
  standard : ∃ j, τ j = 1
  reverse : ∀ j i, τ j i.rev = (τ j i).rev
  trivial : l ≠ .even → ∀ j, τ j = 1
  distinct : ∀ i j : J, i ≠ j → l = .even ∧ ∀ a, V.w a ≠ 0
  opposite : l = .even → 0 < n → (∀ i, V.w (D.coordinateBlock (left l i)) ≠ 0) →
    ∃ j, Equiv.Perm.sign (τ j) = -1

/-- Ordinary and pinned GL matrix models with corresponding torus ratios
compare chamber entry and separate the ordinary labels. -/
def PairedNormStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] {K : Type v} [NormedField K] [CharZero K]
    {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : M ≅ M} (N : NormData α (Iso.refl H)) {L : LeviCoordinates α β}
    {J : Type r} {U : J → GroupScheme (Spec (CommRingCat.of F))} [∀ j, IsAffine (U j).X.left]
    {Q : ∀ j, LeviCoordinates (Iso.refl H) (Iso.refl (U j))}
    {n : ℕ} {k l : Kind} {B : BlockShape (k.dim n)} {D : BlockShape (l.dim n)}
    (A : L.WeightMatrices B K Unit) (C : ∀ j, (Q j).WeightMatrices D K Unit)
    (b : ℤ) (W : PairedWeights (k := k) (n := n) B b)
    (V : PairedWeights (k := l) (n := n) D b) (τ : J → Equiv.Perm (Coord l n)),
    k ≠ .linear → l ≠ .linear → 0 ≤ b → Orientations V τ →
    (∀ i, W.w (B.coordinateBlock (left k i)) = V.w (D.coordinateBlock (left l i))) →
    let ρ := A.rep ()
    let θ := rationalPoints.mapEquiv (geometricTwist α)
    baseChangeBasePoint (toAlgebraicClosure F) G L.z ∈ L.geometricGroupMap.range →
    Function.Surjective ρ →
    (∀ x, ρ (θ x) = glTwist (1 : K ≃ₐ[K] K) (k.dim n) (one_mul _) (ρ x)) →
    (∀ p, A.value () p = ρ p * ρ (θ p)) →
    (∀ j, baseChangeBasePoint (toAlgebraicClosure F) H (Q j).z ∈ (Q j).geometricGroupMap.range) →
    (∀ j g, g ∈ ((C j).rep ()).range ↔ ordinaryMatrices n K l g) →
    (∀ j q, (C j).value () q = (C j).rep () q) →
    (∀ i j, i ≠ j → ∃ g : GeneralLinear (l.dim n) K, PreservesPairing g ∧ g.val.det ≠ 1 ∧
      ∀ q, (C j).rep () q = g⁻¹ * (C i).rep () q * g) →
    (∀ t, let p := N.chart.sourceT t * N.chart.e
           let q := N.chart.targetT (N.chart.ξPoints t) * N.chart.e'
           ∃ (a : Coord k n → Kˣ) (e : PairedDiagonal l n K),
             (ρ p).val = Matrix.diagonal (fun i => (a i : K)) ∧
             (∀ j, ((C j).rep () q).val = Matrix.diagonal (fun i => (e.d (τ j i) : K))) ∧
             ∀ i, ‖((a (left k i) / a (left k i).rev : Kˣ) : K)‖ = ‖(e.d (left l i) : K)‖) →
    ∀ π : Kˣ, ‖(π : K)‖ < 1 →
      let X := A.chamber π W.w
      let Y := fun j => (C j).chamber π V.w
      (∀ i j q, (Q i).enters (Y i) q → (Q j).enters (Y j) q → i = j) ∧
        NormChambers N (L.enters X) (fun j => (Q j).enters (Y j))

end Langlands.Endoscopy.Classification.PrincipalCuts
