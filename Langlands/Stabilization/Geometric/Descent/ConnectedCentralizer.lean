import Langlands.Stabilization.Geometric.Descent.Components
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Descent with connected full centralizer and trivial central data -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F]

theorem Components.Model.subsingleton_of_connected
    {H : GroupScheme (Spec (CommRingCat.of F))} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [ConnectedSpace H.X.left] (m : Components.Model H) :
    Subsingleton (rationalPoints m.group) := by
  have hproj : m.proj.hom.hom = 1 := by
    rw [← Category.id_comp m.proj.hom.hom]
    apply (mem_range_kernelι_iff m.proj (𝟙 H.X)).mp
    rw [m.quotient.2.2.2]
    exact SubgroupFunctor.mem_range.mpr ⟨(IdentityComponent.connectedIso H).inv.hom.hom,
      by rw [← IdentityComponent.connectedIso_hom, ← Grp.comp_hom_hom, Iso.inv_hom_id,
        Grp.id_hom_hom]⟩
  have := m.quotient.1
  have := m.quotient.2.1
  have : Epi m.proj.hom.hom.left := Flat.epi_of_flat_of_surjective _
  have : Epi m.proj.hom.hom := Over.epi_of_epi_left _
  have hid : 𝟙 m.group.X = 1 := by
    apply (cancel_epi m.proj.hom.hom).mp
    rw [Category.comp_id, MonObj.comp_one, hproj]
  have hx (x : rationalPoints m.group) : x = 1 := by
    rw [← Category.comp_id x, hid, MonObj.comp_one]
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

namespace ConnectedCentralizer

variable {Q M : GroupScheme (Spec (CommRingCat.of F))}
  (hQ : IsConnectedReductive Q) (x : rationalPoints Q) {j : M ⟶ Q}
  (hj : (Q.pointCentralizer x).IsRepresentedBy j) (hM : IsConnectedReductive M)

local notation "C" => fullCentralizer hQ x

/-- The full centralizer identified with a given representative. -/
def fullIso : (C).group ≅ M := (C).represents.isoOfIsRepresentedBy hj

@[reassoc (attr := simp)]
theorem fullIso_hom_comp : (fullIso hQ x hj).hom ≫ j = (C).hom :=
  (C).represents.isoOfIsRepresentedBy_hom_comp hj

include hj hM in
theorem reductive : IsConnectedReductive (C).group :=
  IsConnectedReductive.of_iso (fullIso hQ x hj) hM

section Connected

variable [CharZero F] (hc : IsConnectedReductive (fullCentralizer hQ x).group)

/-- With a connected full centralizer the neutral inclusion is an isomorphism. -/
def neutralIso : identityComponent (C).group ≅ (C).group :=
  @IdentityComponent.connectedIso F _ (fullCentralizer hQ x).group _ _ hc.connectedSpace

@[simp]
theorem neutralIso_hom : (neutralIso hQ x hc).hom = identityComponentι (C).group := rfl

include hc in
theorem neutral_represents : (Q.pointCentralizer x).IsRepresentedBy (neutralι hQ x) := by
  refine ⟨(neutralι_closed hQ x).mono_overHom, ?_⟩
  exact (SubgroupFunctor.range_iso_comp (neutralIso hQ x hc) (C).hom).trans (C).represents.2

include hc in
theorem descendant_represents :
    (Q.pointCentralizer x).IsRepresentedBy (descendantι hQ x (𝟙 Q)) := by
  refine ⟨(descendantι_closed hQ x (𝟙 Q)).mono_overHom, ?_⟩
  rw [range_descendantι, SubgroupFunctor.comap_id, (neutral_represents hQ x hc).2]

/-- The preimage used for descent along the identity quotient, identified with
any given model of the full centralizer. -/
def descendantIso : descendant hQ x (𝟙 Q) ≅ M :=
  (descendant_represents hQ x hc).isoOfIsRepresentedBy hj

@[reassoc (attr := simp)]
theorem descendantIso_hom_comp : (descendantIso hQ x hj hc).hom ≫ j = descendantι hQ x (𝟙 Q) :=
  (descendant_represents hQ x hc).isoOfIsRepresentedBy_hom_comp hj

include hc in
theorem component_card :
    Nat.card (RationalComponents hQ x) = 1 ∧ Nat.card (StableComponents hQ x) = 1 := by
  have := hc.connectedSpace
  have : Subsingleton (StableComponents hQ x) :=
    (Components.model (C).group).subsingleton_of_connected
  have : Subsingleton (RationalComponents hQ x) := (componentMap_injective hQ x).subsingleton
  exact ⟨Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩⟩

end Connected
end ConnectedCentralizer
end Langlands.Stabilization.Geometric.Descent
