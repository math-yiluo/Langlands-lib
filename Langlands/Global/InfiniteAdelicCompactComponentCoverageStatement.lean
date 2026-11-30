import Langlands.Global.AdelicGroupPointTopology
import Langlands.Global.InfinitePlaceLeviIwasawaBaseChange
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.Topology.Connected.Basic

/-! # Maximal compact subgroups meet every connected component of `G(F_∞)` -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

/-- For a connected reductive group `G` over a number field `F`, every maximal compact
subgroup of the archimedean point group `G(F_∞) = G(F ⊗_ℚ ℝ)` meets every connected
component of `G(F_∞)`; equivalently `G(F_∞) = K_∞ G(F_∞)⁰`. -/
def InfiniteAdelicCompactComponentCoverageStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))),
    Langlands.GroupScheme.IsConnectedReductive G →
    ∀ (K : Subgroup (InfiniteAdelicGroupPoints F G)), CompactIwasawa.IsMaximalCompact K →
    ∀ g : InfiniteAdelicGroupPoints F G, ∃ k ∈ K, g ∈ connectedComponent k

end Langlands.Global
