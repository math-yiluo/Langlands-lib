import Langlands.Global.AdelicLeviCenterTransferReduction
import Langlands.Global.AdelicLeviCenterCongruenceAssembly
import Langlands.Global.InfiniteAdelicSplitCartanProof
import Langlands.Algebra.HarishChandra.ParabolicIndependence

/-! # Normalized center transfer for Weyl-conjugate parabolics -/

universe u

namespace Langlands.Global

/-- The same enveloping algebra element acts on both normalized Levi restrictions. -/
theorem leviRestrictionCenterTransfer : LeviRestrictionCenterTransferStatement.{u} :=
  leviRestrictionCenterTransferReduction
    (leviRestrictionCenterCongruence_of_components
      Langlands.Algebra.HarishChandra.parabolicIndependence infiniteAdelicSplitCartan)

end Langlands.Global
