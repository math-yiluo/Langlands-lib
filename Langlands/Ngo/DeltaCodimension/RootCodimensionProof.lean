import Langlands.Ngo.DeltaCodimension.RootCodimension
import Langlands.Ngo.DeltaCodimension.StratumIndexProof
import Langlands.Ngo.DeltaCodimension.StratumDiscriminantProof
import Langlands.Ngo.DeltaCodimension.StratumJetsProof
import Langlands.Ngo.DeltaCodimension.StratumClosedProof
import Langlands.AlgebraicGeometry.AffineArcLevelIndependence

/-! # From the jet image to the codimension of the root valuation stratum -/

set_option autoImplicit false

namespace Langlands.Ngo.DeltaCodimension

open AffineJet

universe u v r s

/-- The index identity and the codimension of a nonempty root valuation stratum. -/
theorem rootCodimension : RootCodimensionStatement.{u, v, r, s} := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hgood F w ζ m hζ hS
  constructor
  · intro a ha
    have hi := (stratumIndex_spec k ι X Y P b hgood F w ζ m hζ hS).1
    have hd := (stratumDiscriminant k ι X Y P F w ζ m a ha).2
    apply Nat.eq_of_mul_eq_mul_left (orderOf_pos w)
    rw [← Nat.mul_assoc, Nat.mul_comm (orderOf w) 2, hi, Nat.mul_add, hd]
  · intro N hN
    have hZ := (stratumClosed k ι X Y P b hgood F w ζ m hζ hS N hN).1
    obtain ⟨_, _, hirr, _, hcodim, _⟩ := stratumJets k ι X Y P b hgood F w ζ m hζ hS N hN
    have hpos := lt_of_le_of_lt (Nat.zero_le _) hN
    exact ⟨hZ, hirr, (levelIndependence k _ _ N hpos _ hZ).1, hcodim⟩

end Langlands.Ngo.DeltaCodimension
