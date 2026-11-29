import Langlands.Representation.Archimedean.RealLeviPairing
import Langlands.Representation.Archimedean.RealLeviWitness
import Langlands.Representation.Archimedean.RealLeviChartIntegrable
import Langlands.Representation.Archimedean.RealTieClasses
import Langlands.Representation.Archimedean.RealTemperedIrreducibleProof

/-! # A nonzero real Levi pairing on the standard quotient -/

noncomputable section

open Matrix Langlands.LocalFactor.Archimedean
open scoped TensorProduct Matrix.Norms.Operator

namespace Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

open RealLeviChart RealLeviSlices RealLeviDuality RealLeviPairing RealLeviDensity
  RealLeviWitness RealTieClasses RealInducedStandardBound

/-- For a flattened ordered partition into tied classes, every proper stable
submodule has an inverse-series annihilator with nonzero Levi pairing. Empty
classes are allowed. -/
def RealStandardLeviWitnessStatement : Prop :=
  ∀ (c : ℕ) (dss : Fin c → List RealBlock),
    (∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y) →
    (∀ i j : Fin c, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j,
      realBlockExponent y < realBlockExponent x) →
    ∀ (W : Submodule ℂ (StdSpace (∑ j, sz dss j) (flat dss))),
      IsGKSubmodule (realStandardRep (∑ j, sz dss j) (flat dss))
        (realStandardLie (∑ j, sz dss j) (flat dss)) W → W ≠ ⊤ →
      ∃ (u : DualSpace (∑ j, sz dss j) (flat dss)) (h : StdSpace (∑ j, sz dss j) (flat dss)),
        u ∈ annW W ∧ theta (sz := sz dss) (slots (flat dss) (∑ j, sz dss j)) u h ≠ 0

theorem realStandardLeviWitness : RealStandardLeviWitnessStatement := by
  intro c dss heq hlt W hW hWne
  have hanti := anti_of_tieClasses heq hlt
  have hstrict := strict_of_tieClasses hlt
  have hirr := irreducible_cl realTemperedStandardIrreducible heq
  obtain ⟨φ, hφ, h, hh, hnonzero⟩ := exists_witness realLeviChartIntegrable hanti hstrict hirr
  obtain ⟨u, hu, hcoeff⟩ := exists_density hirr (fun i => ⟨φ i, hφ i⟩) W hW.1 hW.2 hWne
  exact ⟨u, ⟨h, hh⟩, hu, hnonzero u u.2 hcoeff⟩

end Langlands.Archimedean
