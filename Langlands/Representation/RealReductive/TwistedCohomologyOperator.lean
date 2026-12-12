import Langlands.Representation.Archimedean.EquivariantTwistedCohomologyOperatorProof
import Langlands.Representation.RealReductive.Cohomology

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ R.maximalCompact V)
  (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (σK : Representation ℂ R.maximalCompact W)
  (σ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
  (θK : R.maximalCompact →* R.maximalCompact)
  (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra)
  (A : V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] W)
  (h𝔨 : ∀ X ∈ R.harishChandraPair.kAlgebra, D X ∈ R.harishChandraPair.kAlgebra)
  (had : ∀ k X, D (R.harishChandraPair.ad k X) = R.harishChandraPair.ad (θK k) (D X))
  (hK : ∀ k v, A ((ρ.tprod σK) (θK k) v) = (ρ.tprod σK) k (A v))
  (hL : ∀ X v, A (lieTensorRepresentation π σ (D X) v) =
    lieTensorRepresentation π σ X (A v))

include θK h𝔨 had hK hL

/-- Pullback along the inverse twist followed by the coefficient intertwiner gives
an operator satisfying the representative-wise twist rule. Every cocycle has a
transported cocycle, so this operator is unique. -/
theorem twistedCohomologyOperator_existsUnique (q : ℕ) :
    ∃! T, R.IsTwistedCohomologyOperator ρ π σK σ D.toLinearMap A q T := by
  exact equivariantTwistedCohomologyOperator R.harishChandraPair (ρ.tprod σK)
    (lieTensorRepresentation π σ) θK D A h𝔨 had hK hL q

/-- For compatible inverse twist maps and a coefficient intertwiner, the twisted
Euler–Poincaré number is determined by the coefficient and argument maps. -/
theorem twistedEulerPoincare_unique {e e' : ℂ}
    (he : R.HasTwistedEulerPoincare ρ π σK σ D.toLinearMap A e)
    (he' : R.HasTwistedEulerPoincare ρ π σK σ D.toLinearMap A e') : e = e' := by
  obtain ⟨T, hT, rfl⟩ := he
  obtain ⟨T', hT', rfl⟩ := he'
  have h (q : ℕ) : T q = T' q := by
    obtain ⟨T₀, _, hu⟩ := twistedCohomologyOperator_existsUnique R ρ π σK σ
      θK D A h𝔨 had hK hL q
    exact (hu _ (hT q)).trans (hu _ (hT' q)).symm
  simp only [h]

end Langlands.RealReductive
