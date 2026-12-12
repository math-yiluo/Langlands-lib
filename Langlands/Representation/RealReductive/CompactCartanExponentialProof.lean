import Langlands.Representation.RealReductive.CompactCartanExponentialStatement
import Langlands.Representation.RealReductive.ConnectedCompactCartan
import Langlands.Representation.RealReductive.IdentityComponentCompactCartan

/-! # Exponential surjectivity on a compact Cartan subgroup -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Every point of the compact Cartan subgroup is an exponential of its Cartan Lie algebra. -/
theorem compactCartanExponential (R : RealReductiveGroup A G) :
    CompactCartanExponentialStatement R := by
  intro 𝔱 h𝔱 b
  let S := R.identityComponent
  let 𝔱₁ := R.identityComponentCartan 𝔱
  let : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have h𝔱₁ : S.IsCompactCartan 𝔱₁ := R.isCompactCartan_identityComponentCartan 𝔱 h𝔱
  let g : Subgroup.connectedComponentOfOne G :=
    ⟨b, (R.mem_compactCartanSubgroup.mp b.property).1⟩
  have hg : g ∈ S.compactCartanSubgroup 𝔱₁ := by
    change g ∈ R.identityComponent.compactCartanSubgroup (R.identityComponentCartan 𝔱)
    rw [R.compactCartanSubgroup_identityComponentCartan, Subgroup.mem_subgroupOf]
    exact b.property
  let e := S.fullSliceEquiv (S.zeroGroup_eq_top_of_isCompactCartan h𝔱₁)
  have hc : ConnectedSpace S.zeroGroup := e.symm.surjective.connectedSpace e.symm.continuous
  let b₀ := S.connectedCompactCartanEquiv h𝔱₁ ⟨g, hg⟩
  obtain ⟨X, hX⟩ := ellipticCartanSubgroupExp S hc 𝔱₁ h𝔱₁.isEllipticCartan
    (b₀ : S.zeroGroup) b₀.property
  refine ⟨R.cartanEquivFromIdentityComponent 𝔱 (S.cartanZeroToCartan 𝔱₁ X), ?_⟩
  change R.exp (R.identityComponentLieEquiv (S.cartanZeroToCartan 𝔱₁ X)) = (b : G)
  rw [← R.coe_identityComponent_exp, ← S.coe_cartanZeroExp, hX]
  rfl

end Langlands.RealReductive
