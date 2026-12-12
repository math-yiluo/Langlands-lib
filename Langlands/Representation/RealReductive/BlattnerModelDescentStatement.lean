import Langlands.Representation.RealReductive.BlattnerModel
import Langlands.Representation.RealReductive.CompactCartanIntegralCover

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Descent of any model at the pulled back parameter through a compatible cover. -/
def BlattnerModelDescentStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  ∀ (𝔹 : Type u) [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
    [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹]
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (S : RealReductiveGroup 𝔹 H), ConnectedSpace H →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (𝔰 : LieSubalgebra ℝ S.lieAlgebra),
    R.IsCompactCartan 𝔱 → S.IsCompactCartan 𝔰 →
  ∀ (p : H →* G) (e : 𝔰 ≃ₗ[ℝ] 𝔱), IsCompactCartanCover R S 𝔱 𝔰 p e →
  ∀ (lam : 𝔱 →ₗ[ℝ] ℂ), R.IsHarishChandraParameter 𝔱 lam → R.IsRegularParameter 𝔱 lam →
    let ν := lam ∘ₗ e.toLinearMap
    S.IsHarishChandraParameter 𝔰 ν → S.IsRegularParameter 𝔰 ν →
    ∀ X : GKModule.{u, v, w} S, S.IsBlattnerModel 𝔰 ν X →
      ∃ (Y : GKModule.{u, v, w} R) (F : X.Space ≃ₗ[ℂ] Y.Space), R.IsBlattnerModel 𝔱 lam Y ∧
        ∀ (k : S.maximalCompact) (hk : p (k : H) ∈ R.maximalCompact) (x : X.Space),
          F (X.compactAction k x) = Y.compactAction ⟨p k, hk⟩ (F x)

end Langlands.RealReductive
