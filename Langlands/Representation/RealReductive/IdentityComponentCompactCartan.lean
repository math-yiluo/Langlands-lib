import Langlands.Representation.RealReductive.EllipticCartanStructure
import Langlands.Representation.RealReductive.HarishChandraParameter
import Langlands.Representation.RealReductive.IdentityComponentTestFunction

/-! # Compact Cartans under passage to the identity component -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "R₁" => RealReductiveGroup.identityComponent R

/-- The Lie algebra of the identity component, with its Lie bracket, is the ambient Lie algebra. -/
def identityComponentLieAlgEquiv : R.identityComponent.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra :=
  { R.identityComponentLieEquiv with map_lie' := rfl }

theorem identityComponentLieAlgEquiv_adjoint (g : H) (X : R.identityComponent.lieAlgebra) :
    R.identityComponentLieAlgEquiv (R.identityComponent.adjoint g X) =
      R.adjoint (g : G) (R.identityComponentLieAlgEquiv X) := by
  apply Subtype.ext
  change ((R.identityComponent.adjoint g X : R.identityComponent.lieAlgebra) : A) = _
  rw [coe_adjoint_apply, coe_adjoint_apply, identityComponent_toUnits]
  rfl

variable (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

/-- A Lie subalgebra viewed in the Lie algebra of the identity component. -/
def identityComponentCartan : LieSubalgebra ℝ R.identityComponent.lieAlgebra :=
  𝔱.comap R.identityComponentLieAlgEquiv.toLieHom

local notation "𝔱₁" => identityComponentCartan R 𝔱

/-- The two realizations of the Cartan are canonically Lie isomorphic. -/
def cartanEquivFromIdentityComponent : 𝔱₁ ≃ₗ⁅ℝ⁆ 𝔱 :=
  R.identityComponentLieAlgEquiv.ofSubalgebras _ _ (by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hX
      obtain ⟨Y, rfl⟩ := R.identityComponentLieAlgEquiv.surjective X
      exact ⟨Y, hX, rfl⟩)

theorem isCompactCartan_identityComponentCartan (ht : R.IsCompactCartan 𝔱) :
    R.identityComponent.IsCompactCartan 𝔱₁ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let : LieRing.IsNilpotent 𝔱 := ht.1.nilpotent
    exact (R.cartanEquivFromIdentityComponent 𝔱).injective.lieAlgebra_isNilpotent
  · apply le_antisymm ?_ (LieSubalgebra.le_normalizer _)
    intro X hX
    change R.identityComponentLieAlgEquiv X ∈ 𝔱
    rw [← ht.1.self_normalizing]
    apply (𝔱.mem_normalizer_iff _).mpr
    intro Y hY
    obtain ⟨Y, rfl⟩ := R.identityComponentLieAlgEquiv.surjective Y
    have hb := ((𝔱₁).mem_normalizer_iff X).mp hX Y hY
    change R.identityComponentLieAlgEquiv ⁅X, Y⁆ ∈ 𝔱 at hb
    rwa [LieEquiv.map_lie] at hb
  · intro X hX
    exact R.identityComponent.mem_realKAlgebra.mpr
      (R.mem_realKAlgebra.mp (ht.2 hX))

local notation "B" => compactCartanSubgroup R 𝔱
local notation "B₁" => compactCartanSubgroup R₁ 𝔱₁
local notation "N" => weylNormalizer H B
local notation "N₁" => weylNormalizer (Subgroup.connectedComponentOfOne H) B₁

private theorem connectedComponentOfOne_identityComponent :
    Subgroup.connectedComponentOfOne H = ⊤ := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact connectedComponentOfOne_eq_top

/-- Compact Cartan subgroups in the identity component have the same elements as in the
original group. -/
theorem compactCartanSubgroup_identityComponentCartan : B₁ = (B).subgroupOf H := by
  ext g
  have hg : (g : G) ∈ H := g.2
  rw [R.identityComponent.mem_compactCartanSubgroup, connectedComponentOfOne_identityComponent,
    and_iff_right (Subgroup.mem_top g), Subgroup.mem_subgroupOf, R.mem_compactCartanSubgroup,
    and_iff_right hg]
  constructor
  · intro h X hX
    obtain ⟨Y, rfl⟩ := R.identityComponentLieAlgEquiv.surjective X
    exact (R.identityComponentLieAlgEquiv_adjoint g Y).symm.trans
      (congrArg R.identityComponentLieAlgEquiv (h Y hX))
  · intro h X hX
    apply R.identityComponentLieAlgEquiv.injective
    exact (R.identityComponentLieAlgEquiv_adjoint g X).trans (h _ hX)

/-- The comparison of compact Cartan groups is induced by the inclusion of the identity component. -/
def compactCartanEquivFromIdentityComponent : B₁ ≃* B :=
  (MulEquiv.subgroupCongr (R.compactCartanSubgroup_identityComponentCartan 𝔱)).trans
    (Subgroup.subgroupOfEquivOfLe (R.compactCartanSubgroup_le_connectedComponentOfOne 𝔱))

@[simp]
theorem coe_compactCartanEquivFromIdentityComponent (b : B₁) :
    (R.compactCartanEquivFromIdentityComponent 𝔱 b : G) = ((b : H) : G) := rfl

private theorem mem_identityComponentCompactNormalizer (g : H) :
    g ∈ N₁ ↔ (g : G) ∈ N := by
  have hg : (g : G) ∈ H := g.2
  rw [weylNormalizer, weylNormalizer, connectedComponentOfOne_identityComponent, top_inf_eq,
    R.compactCartanSubgroup_identityComponentCartan 𝔱,
    ← Subgroup.subgroupOf_normalizer_eq (R.compactCartanSubgroup_le_connectedComponentOfOne 𝔱),
    Subgroup.mem_subgroupOf, Subgroup.mem_inf, and_iff_right hg]

/-- Compact Cartan normalizer elements agree under the inclusion of the identity component. -/
def identityComponentCompactNormalizerEquiv : N₁ ≃* N where
  toFun n := ⟨(n.1 : G), (R.mem_identityComponentCompactNormalizer 𝔱 n.1).mp n.2⟩
  invFun n := ⟨⟨n, n.2.1⟩, (R.mem_identityComponentCompactNormalizer 𝔱 _).mpr n.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem mem_centralizer_identityComponentCompactCartan (g : H) :
    g ∈ Subgroup.centralizer (B₁ : Set H) ↔ (g : G) ∈ Subgroup.centralizer (B : Set G) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h b hb
    let b' : H := ⟨b, R.compactCartanSubgroup_le_connectedComponentOfOne 𝔱 hb⟩
    have hb' : b' ∈ B₁ := by
      rw [R.compactCartanSubgroup_identityComponentCartan 𝔱]
      exact hb
    exact congrArg Subtype.val (h b' hb')
  · intro h b hb
    rw [R.compactCartanSubgroup_identityComponentCartan 𝔱] at hb
    exact Subtype.ext (h b hb)

/-- The compact Weyl quotient is unchanged when the group is replaced by its identity component. -/
def identityComponentCompactWeylEquiv :
    R.identityComponent.compactWeylGroup 𝔱₁ ≃* R.compactWeylGroup 𝔱 := by
  let e := R.identityComponentCompactNormalizerEquiv 𝔱
  apply QuotientGroup.congr _ _ e
  rw [weylConjugation_ker, weylConjugation_ker]
  ext n
  have hn : (n : G) ∈ H := n.2.1
  have hm : (e.symm n : H) ∈ Subgroup.connectedComponentOfOne H := (e.symm n).2.1
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf,
    Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_inf, and_iff_right hm, and_iff_right hn]
  exact R.mem_centralizer_identityComponentCompactCartan 𝔱 (e.symm n : H)

@[simp]
theorem identityComponentCompactWeylEquiv_mk (n : N₁) :
    R.identityComponentCompactWeylEquiv 𝔱 (QuotientGroup.mk n) =
      QuotientGroup.mk (R.identityComponentCompactNormalizerEquiv 𝔱 n) := rfl

end Langlands.RealReductive.RealReductiveGroup
