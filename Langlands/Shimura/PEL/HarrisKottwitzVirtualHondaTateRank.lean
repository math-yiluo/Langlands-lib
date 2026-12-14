import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLocalEnd

/-! # Multiplicity of a faithful realization of the field centralizer -/

set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- The expected total dimension is equivalent to realizing the full field
centralizer. In that case the module is free over the extended field algebra. -/
def VirtualEndRankStatement {M L C V : Type} [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M]
    [Field L] [Algebra ℚ L] [Ring C] [Algebra ℚ C] [Algebra M C] [IsScalarTower ℚ M C]
    [FiniteDimensional M C] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (F : L ⊗[ℚ] C →ₐ[L] Module.End L V) (n : ℕ) : Prop :=
  let full := ∀ T, (∀ a : M, Commute (F (1 ⊗ₜ[ℚ] algebraMap M C a)) T) → T ∈ F.range
  Function.Injective F → Module.finrank M C = n * n →
  (full ↔ Module.finrank L V = n * Module.finrank ℚ M) ∧
  (full → ∃ e : (Fin n → L ⊗[ℚ] M) ≃ₗ[L] V, ∀ (a : L) (m : M) x,
    e (fun i => (a ⊗ₜ[ℚ] m) * x i) = F (a ⊗ₜ[ℚ] algebraMap M C m) (e x))

end Langlands.Shimura.PEL.KottwitzPointCount
