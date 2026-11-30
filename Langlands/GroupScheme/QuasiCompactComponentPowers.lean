import Langlands.GroupScheme.ComponentPointQuotient
import Langlands.GroupScheme.RelativeIdentityComponent.OpenSubgroup
import Langlands.GroupScheme.FiniteEtaleImage

/-! # Powers of rational points in the identity component of a quasi-compact field group -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IdentityComponent

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))

/-- A quasi-compact group scheme locally of finite type over a field has finitely many
connected components. -/
theorem finite_connectedComponents_of_quasiCompact
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] :
    Finite (_root_.ConnectedComponents G.X.left) := by
  let : IsLocallyNoetherian G.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  let : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  let : DiscreteTopology (_root_.ConnectedComponents G.X.left) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro c
    obtain ⟨p, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
    rw [← _root_.ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    exact Langlands.AlgebraicGeometry.locallyNoetherianConnectedComponentOpen_proof G.X.left p
  exact finite_of_compact_of_discrete

/-- The rational-point component quotient of a quasi-compact group scheme locally of finite
type over a field is finite. -/
theorem finite_componentPointQuotient_of_quasiCompact
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] :
    Finite (ComponentPointQuotient G) := by
  have := finite_connectedComponents_of_quasiCompact G
  exact Finite.of_injective (componentPointEmbedding G) (componentPointEmbedding G).injective

/-- In a quasi-compact group scheme locally of finite type over a field, a fixed positive power
of every rational point lies in the identity component. -/
theorem exists_pos_pow_mem_rationalIdentityKernel
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] :
    ∃ e : ℕ, 0 < e ∧ ∀ x : rationalPoints G, x ^ e ∈ rationalIdentityKernel G := by
  have := finite_componentPointQuotient_of_quasiCompact G
  refine ⟨Nat.card (ComponentPointQuotient G), Nat.card_pos, fun x => ?_⟩
  rw [← ker_componentPointProjection, MonoidHom.mem_ker, map_pow]
  exact pow_card_eq_one'

/-- A rational point of a smooth field group lying in the identity component factors through
every open subgroup. -/
theorem exists_lift_of_mem_rationalIdentityKernel [Smooth G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of k))} (i : H ⟶ G) [IsOpenImmersion i.hom.hom.left]
    (x : rationalPoints G) (hx : x ∈ rationalIdentityKernel G) :
    ∃ y : rationalPoints H, y ≫ i.hom.hom = x := by
  change _root_.ConnectedComponents.mk (x.left (basePoint k)) =
    _root_.ConnectedComponents.mk (identityPoint G) at hx
  rw [_root_.ConnectedComponents.coe_eq_coe'] at hx
  have hrange : Set.range x.left ⊆ Set.range i.hom.hom.left := by
    rintro _ ⟨p, rfl⟩
    have hp : p = basePoint k := @Subsingleton.elim (Spec (CommRingCat.of k)) _ p _
    rw [hp]
    exact RelativeIdentityComponent.identitySet_subset_range_of_open i hx
  exact ⟨FiniteEtaleImage.liftOver i.hom.hom x hrange, FiniteEtaleImage.liftOver_fac _ _ _⟩

/-- In a smooth quasi-compact group scheme over a field, a fixed positive power of every
rational point factors through any open subgroup. -/
theorem exists_pos_pow_lift_of_isOpenImmersion [Smooth G.X.hom] [QuasiCompact G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of k))} (i : H ⟶ G) [IsOpenImmersion i.hom.hom.left] :
    ∃ e : ℕ, 0 < e ∧ ∀ x : rationalPoints G, ∃ y : rationalPoints H, y ≫ i.hom.hom = x ^ e := by
  obtain ⟨e, he, h⟩ := exists_pos_pow_mem_rationalIdentityKernel G
  exact ⟨e, he, fun x => exists_lift_of_mem_rationalIdentityKernel G i _ (h x)⟩

end Langlands.GroupScheme.IdentityComponent
