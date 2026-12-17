import Langlands.Ngo.DeltaCodimension.RootPartition
import Langlands.Ngo.DeltaCodimension.CartanActionProof
import Langlands.Ngo.DeltaCodimension.RootLabelProof
import Langlands.Ngo.DeltaCodimension.StratumDiscriminantProof
import Langlands.Ngo.Local.CameralArcProof

/-! # The conductor on a root valuation stratum -/

set_option autoImplicit false
noncomputable section

universe u v w z

namespace Langlands.Ngo.DeltaCodimension

open RootValuation
open scoped Langlands.Ngo.Local

/-- The inertia conductor at any lift is the rank defect of the Weyl element
labelling the stratum. -/
theorem stratumConductor : StratumConductorStatement.{u, v, w, z} := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hb ξ hξ F w m a ha x hx h
  let _ := Fintype.ofFinite ι
  have hreg := (stratumDiscriminant k ι X Y P F w (rootRotation P ξ w) m a ha).1
  have lifts := (Local.cameralMonodromyOfRegularArc k ι X Y P b hb (invariantArc F a) hreg).2
  obtain ⟨_, -, -, -, -, hrot⟩ := lifts x hx
  obtain ⟨σ, hσ⟩ := (hrot ξ hξ).1
  have hlabel := (rootLabel k ι X Y P b hb ξ σ hξ hσ w).2.2 F a m
  obtain ⟨y, hy, hfree, hw, -⟩ := hlabel.mp ha
  obtain ⟨_, -, -, -, hind, hgen⟩ := lifts y hy
  calc
    Local.cameralConductor P x h = Local.cameralConductor P y hfree := hind x hx h
    _ = Local.generatorConductor (Local.lieAction k P) (Local.cameralMonodromy P y hfree σ) :=
      ((hgen ξ hξ).2 σ hσ).2
    _ = Local.generatorConductor (Local.lieAction k P) w := by rw [hw]
    _ = conductor (Local.lieAction k P w) :=
      (cartanAction k ι X Y P _ (Module.finBasis ℤ X) w).1.symm

end Langlands.Ngo.DeltaCodimension
