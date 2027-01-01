import Langlands.Endoscopy.GenericIntertwining.PadicAdjacentRegularity
import Langlands.Endoscopy.GenericIntertwining.BlockValuation
import Langlands.Endoscopy.Classical.SplitBCSingleCut
import Langlands.Endoscopy.Classical.TitsSplitBC

/-! # A single height wall for a split classical maximal parabolic -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ArthurNormalization SelfDualBlocks
open EvenOrthogonal.Cuts (single)
open scoped Classical Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u

/-- For one cut in a symplectic or odd special orthogonal flag, the actual block
valuations and signed scalar exponents admit a common wall given Iwasawa height data. -/
def SplitSingleHeightStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) {n : ℕ}
    (i : Fin n) (K : Subgroup (SplitBC.points b n F.Carrier)),
    let lab := SplitBC.cutLabel b (single i)
    let L := BC.level b (single i)
    let std := fun d : EvenOrthogonal.Cuts n => SplitBC.standardParabolic (b := b) F d
    let M := (std (single i)).M
    let H := splitBCBlockValuation F b (single i)
    ∀ wt : Fin (shape lab).length → Lattice n,
      (∀ x j, wt ((shape lab).coordinateBlock x) j =
        (if L.level j = -lab x then 1 else 0) - (if L.level j = lab x then 1 else 0)) →
      (∀ j, wt j ∈ L.splitCenter) →
      (∀ P ∈ parabolicsWithLevi std M, P.HeightData K H) →
      AdjacentHeightWalls std M K H (BC.frame F b n) L wt

end Langlands.Endoscopy.GenericIntertwining
