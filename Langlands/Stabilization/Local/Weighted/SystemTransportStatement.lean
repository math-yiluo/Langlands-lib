import Langlands.Stabilization.Local.Weighted.GeometricSystem

/-! # Independence of the comparison family from character coordinates -/

noncomputable section
open Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- Transport the two centralizer calculations to another point at the
level of their roots and vectors after restriction to the source component. -/
def RestrictionTransport {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : Submodule ℝ E) (T T' : Finset E) (ρ ρ' : E → E) : Prop :=
  ∃ e : E → E, Set.BijOn e T T' ∧ ∀ β ∈ T,
    restrictedRoot a (e β) = restrictedRoot a β ∧ restrictedRoot a (ρ' (e β)) = restrictedRoot a (ρ β)

/-- Comparison at one depends only on the restricted vector differences
when the nonzero restrictions agree. Conjugacy transport implies class invariance. -/
def SystemTransportLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F}
    (H : SystemIntervals.{w,v} Y E),
    let X := fun p => (restrictedRoots H.a (H.T p ∪ H.U p)).erase 0
    let v := fun p α => projectedRho H.a (H.T p) (H.ρ p) α - projectedRho H.a (H.U p) (H.τ p) α
    let c := fun p => twistedComparisonAtOne H.a F (H.T p) (H.U p) (H.ρ p) (H.τ p) (H.χ p)
    let moves := fun p q => RestrictionTransport H.a (H.T p) (H.T q) (H.ρ p) (H.ρ q) ∧
      RestrictionTransport H.a (H.U p) (H.U q) (H.τ p) (H.τ q)
    (∀ p q, moves p q → X p = X q ∧ v p = v q) ∧
    (∀ p q, H.RootsMatch p → H.RootsMatch q → X p = X q → (∀ α ∈ X p, v p α = v q α) →
      c p = c q ∧ H.scalar p = H.scalar q) ∧
    ((∀ p, H.RootsMatch p) → (∀ p q, q ∈ pointOrbit (Y ⊤) p → moves p q) → H.ClassInvariant)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RestrictionTransport
#check Langlands.Stabilization.Local.Weighted.SystemTransportLaws
