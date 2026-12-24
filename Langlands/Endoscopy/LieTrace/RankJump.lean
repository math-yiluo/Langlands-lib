import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Adjoint rank on a transverse slice through a raising element -/

namespace Langlands.Endoscopy.LieTrace
open Module Filter LieAlgebra
open scoped _root_.Topology
universe u v

/-- Near the base point of a transverse slice with no weight two, every
other raising element on the slice has strictly larger adjoint rank. -/
def RankJumpStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]
    {L : Type v} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [TopologicalSpace L] [IsModuleTopology F L] {h z f : L}, IsSl2Triple h z f →
    ∀ W : Submodule F L, IsCompl (ad F L z).range W → (∀ w ∈ W, ⁅h, w⁆ ∈ W) →
    (∀ w ∈ W, ⁅h, w⁆ = (2 : F) • w → w = 0) →
    ∀ᶠ w in 𝓝 (0 : L), w ∈ W → w ≠ 0 → (∃ h' f' : L, IsSl2Triple h' (z + w) f') →
      finrank F (ad F L z).range < finrank F (ad F L (z + w)).range

end Langlands.Endoscopy.LieTrace
