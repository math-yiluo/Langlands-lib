import Langlands.Endoscopy.Classification.LocalPrincipalSignedNorm
import Langlands.Endoscopy.Classical.SelfDualWeyl
import Langlands.Endoscopy.GLTwist

/-! # Monomial representatives for signed Levi assignments -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer ClassicalTits SelfDualBlocks
open scoped PointInstances
universe u v

/-- A monomial representative whose twist has the same support gives a lift of a
signed assignment. For a full GL representation with the pinned involution the
norm of a diagonal is the ratio of opposite entries and every assignment lifts. -/
def MonomialLiftsStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] {K : Type v} [NormedField K]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    {α : G ≅ G} {β : M ≅ M} {L : LeviCoordinates α β}
    {n : ℕ} {k : Kind} {B : BlockShape (k.dim n)} (A : L.WeightMatrices B K Unit)
    (p : rationalPoints (geometricGroup G)),
    let ρ := A.rep ()
    let θ := rationalPoints.mapEquiv (geometricTwist α)
    baseChangeBasePoint (toAlgebraicClosure F) G L.z ∈ L.geometricGroupMap.range →
    (ρ p).val.IsDiag →
    (∀ (d : PairedDiagonal k n K) (s : Signed n) (x : rationalPoints (geometricGroup G))
      (σ τ : Equiv.Perm (Coord k n)) (c : Coord k n → Kˣ),
      ρ x = monomial σ c → (∀ i j, i ≠ σ j → ρ (θ x) i j = 0) →
      (A.value () p).val = Matrix.diagonal (fun i => (d.d (τ i) : K)) →
      (∀ i, τ (σ i) = row k s i) → d.lifts A p s) ∧
    (k ≠ .linear → Function.Surjective ρ →
      (∀ x, ρ (θ x) = glTwist (1 : K ≃ₐ[K] K) (k.dim n) (one_mul _) (ρ x)) →
      A.value () p = ρ p * ρ (θ p) →
      ∀ (t : Coord k n → Kˣ), (ρ p).val = Matrix.diagonal (fun i => (t i : K)) →
        ∃ d : PairedDiagonal k n K, (∀ i, d.d i = t i / t i.rev) ∧
          (A.value () p).val = Matrix.diagonal (fun i => (d.d i : K)) ∧
          ∀ s, d.lifts A p s)

end Langlands.Endoscopy.Classification.PrincipalCuts
