import Langlands.Endoscopy.GenericIntertwining.BlockValuation
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Topology.CompactOpen.NeighborhoodBasis
import Langlands.Representation.Plancherel.StandardIntertwiningIntegral

/-! # Topology of the standard Levi subgroups of p-adic `Sp_{2n}` and `SO_{2n+1}`

A closed subgroup of a locally compact non-archimedean group has arbitrarily small compact
open subgroups (`Langlands.Plancherel.StandardIntertwining.compactCofinal`). The standard Levi subgroups
of `SplitBC.points b n F` are closed, so this applies to them
(`splitBC_exists_isCompact_openSubgroup_le_levi`).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {b : SplitBC.Family} {n : ℕ}

/-- The standard Levi subgroup of the cut `c` is closed in `SplitBC.points b n F`. -/
theorem splitBC_isClosed_levi (c : EvenOrthogonal.Cuts n) :
    IsClosed ((SplitBC.standardParabolic (b := b) F c).M : Set (SplitBC.points b n F.Carrier)) :=
  ((SelfDualBlocks.shape (SplitBC.cutLabel b c)).isClosed_leviSubgroup F.Carrier).preimage
    continuous_subtype_val

/-- Compact open subgroups are cofinal among the open subgroups of a standard Levi subgroup
of `SplitBC.points b n F`. -/
theorem splitBC_exists_isCompact_openSubgroup_le_levi (c : EvenOrthogonal.Cuts n)
    (L : OpenSubgroup (SplitBC.standardParabolic (b := b) F c).M) :
    ∃ L' : OpenSubgroup (SplitBC.standardParabolic (b := b) F c).M,
      IsCompact (L' : Set (SplitBC.standardParabolic (b := b) F c).M) ∧ L' ≤ L :=
  Langlands.Plancherel.StandardIntertwining.compactCofinal (splitBC_isClosed_levi F c) L

end Langlands.Endoscopy.GenericIntertwining
