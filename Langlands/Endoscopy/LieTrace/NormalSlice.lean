import Langlands.Endoscopy.LieTrace.RankJump

/-! # A transverse slice with nonpositive weights -/

namespace Langlands.Endoscopy.LieTrace
open Module Filter LieAlgebra
open scoped _root_.Topology
universe u v

/-- A rational triple admits a transverse space with a basis of nonpositive
integral weights. On the corresponding affine slice a nearby distinct raising
element has larger adjoint rank. -/
def NormalSliceStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] [TopologicalSpace k] [IsTopologicalRing k] [T1Space k]
    {L : Type v} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    [TopologicalSpace L] [IsModuleTopology k L] {h z f : L}, IsSl2Triple h z f →
    ∃ W : Submodule k L, IsCompl (ad k L z).range W ∧
      (∃ (b : Basis (Fin (finrank k W)) k W) (m : Fin (finrank k W) → ℕ),
        ∀ i, ⁅h, (b i : L)⁆ = (-(m i : k)) • (b i : L)) ∧
      ∀ᶠ w in 𝓝 (0 : L), w ∈ W → w ≠ 0 → (∃ h' f' : L, IsSl2Triple h' (z + w) f') →
        finrank k (ad k L z).range < finrank k (ad k L (z + w)).range

end Langlands.Endoscopy.LieTrace
