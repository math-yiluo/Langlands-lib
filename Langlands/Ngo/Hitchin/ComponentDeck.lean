import Langlands.Ngo.Hitchin.NormalizedAction
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes

/-! # The action on the marked connected component -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.AlgebraicGeometry
universe u v

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace ComponentDeck

variable {G : Type v} [Group G] {Y Z : Scheme.{u}} [IsLocallyNoetherian Z] (x : Z)

/-- The actual connected component selected by the marked point. -/
abbrev part := componentScheme Z (.mk x)

/-- The inclusion of the marked component. -/
abbrev inclusion : part x ⟶ Z := componentι Z (.mk x)

theorem range_inclusion : Set.range (inclusion x) = connectedComponent x := by
  rw [inclusion, componentι, Scheme.Opens.range_ι, componentOpen_mk]

theorem closed : IsClosedImmersion (inclusion x) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [range_inclusion]
  exact isClosed_connectedComponent

variable {k : Type u} [Field k] (z : Spec (.of k) ⟶ Z)

/-- The same mark valued in its connected component. -/
def mark : Spec (.of k) ⟶ part (z (IsLocalRing.closedPoint k)) :=
  IsOpenImmersion.lift (inclusion _) z (by
    rw [range_inclusion]
    rintro _ ⟨b, rfl⟩
    rw [Subsingleton.elim b (IsLocalRing.closedPoint k)]
    exact mem_connectedComponent)

@[reassoc (attr := simp)] theorem mark_inclusion :
    mark z ≫ inclusion (z (IsLocalRing.closedPoint k)) = z :=
  IsOpenImmersion.lift_fac _ _ _

variable (σ : G →* Aut Z) {U : Subgroup G} (hU : U ≤ componentStabilizer σ x)

private def restrictHom (h : U ≤ componentStabilizer σ x) (g : U) : part x ⟶ part x :=
  componentHomTo (σ g).asIso.hom (.mk x) (.mk x) (by
    rw [componentMap_mk]
    exact ConnectedComponents.coe_eq_coe'.mpr (h g.property))

@[reassoc] private theorem restrictHom_inclusion (h : U ≤ componentStabilizer σ x) (g : U) :
    restrictHom x σ h g ≫ inclusion x = inclusion x ≫ (σ g).asIso.hom :=
  componentHomTo_ι _ _ _ _

private theorem restrictHom_mul (h : U ≤ componentStabilizer σ x) (g j : U) :
    restrictHom x σ h (g * j) = restrictHom x σ h j ≫ restrictHom x σ h g := by
  rw [← cancel_mono (inclusion x), restrictHom_inclusion, Category.assoc,
    restrictHom_inclusion, restrictHom_inclusion_assoc, Subgroup.coe_mul, map_mul,
    Aut.mul_asIso, Iso.trans_hom]

private theorem restrictHom_one (h : U ≤ componentStabilizer σ x) :
    restrictHom x σ h 1 = 𝟙 _ := by
  rw [← cancel_mono (inclusion x), restrictHom_inclusion, Subgroup.coe_one, map_one,
    Aut.one_asIso, Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- Restrict the action of any subgroup stabilizing the component. -/
def action (h : U ≤ componentStabilizer σ x) : U →* Aut (part x) where
  toFun g := Aut.of {
    hom := restrictHom x σ h g
    inv := restrictHom x σ h g⁻¹
    hom_inv_id := by rw [← restrictHom_mul, inv_mul_cancel, restrictHom_one]
    inv_hom_id := by rw [← restrictHom_mul, mul_inv_cancel, restrictHom_one] }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    exact restrictHom_one x σ h
  map_mul' g j := by
    apply Aut.ext
    apply Iso.ext
    exact restrictHom_mul x σ h g j

@[reassoc] theorem action_inclusion (g : U) :
    (action x σ hU g).asIso.hom ≫ inclusion x = inclusion x ≫ (σ g).asIso.hom :=
  restrictHom_inclusion x σ hU g

theorem fixed_iff (g : U) :
    HasGeometricFixedPointIn (σ g).asIso.hom (connectedComponent x) ↔
      ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (p : Spec (.of Ω) ⟶ part x),
        p ≫ (action x σ hU g).asIso.hom = p := by
  constructor
  · rintro ⟨Ω, _, _, p, hp, hr⟩
    rw [← range_inclusion] at hr
    let b := IsOpenImmersion.lift (inclusion x) p hr
    have hb : b ≫ inclusion x = p := IsOpenImmersion.lift_fac _ _ _
    refine ⟨Ω, inferInstance, inferInstance, b, ?_⟩
    rw [← cancel_mono (inclusion x), Category.assoc, action_inclusion, ← Category.assoc, hb, hp]
  · rintro ⟨Ω, _, _, p, hp⟩
    refine ⟨Ω, inferInstance, inferInstance, p ≫ inclusion x, ?_, ?_⟩
    · rw [Category.assoc, ← action_inclusion x σ hU g, ← Category.assoc, hp]
    · rw [← range_inclusion]
      rintro _ ⟨y, rfl⟩
      exact ⟨p y, rfl⟩

/-- Geometric fixed points of the restricted action generate the inertia
of the selected component after inclusion into the full group. -/
theorem inertia (e : U = componentStabilizer σ x) :
    (Subgroup.closure {g : U | ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω)
      (p : Spec (.of Ω) ⟶ part x), p ≫ (action x σ e.le g).asIso.hom = p}).map U.subtype =
      componentInertia σ x := by
  rw [MonoidHom.map_closure, componentInertia]
  congr 1
  ext g
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e.le j.property, (fixed_iff x σ e.le j).mpr hj⟩
  · rintro ⟨hg, hf⟩
    exact ⟨⟨g, e.ge hg⟩, (fixed_iff x σ e.le ⟨g, e.ge hg⟩).mp hf, rfl⟩

section Over

variable {C : Over Y} (ν : Z ⟶ C.left) (τ : G →* Aut (Over.mk (ν ≫ C.hom)))
  (h : U ≤ componentStabilizer (underlyingAction τ) x)

/-- The stabilizer action on the component of a scheme over a relative cover,
viewed over the base of the cover. -/
def overAction (hU : U ≤ componentStabilizer (underlyingAction τ) x) :
    U →* Aut (Over.mk ((inclusion x ≫ ν) ≫ C.hom)) :=
  actionOver _ (action x (underlyingAction τ) hU) (by
    intro g
    rw [Category.assoc (inclusion x), action_inclusion_assoc]
    exact congrArg (fun f => inclusion x ≫ f) (underlyingAction_hom τ (g : G)))

@[reassoc] theorem overAction_inclusion (g : U) :
    (overAction x ν τ h g).asIso.hom.left ≫ inclusion x = inclusion x ≫ (τ g).asIso.hom.left :=
  action_inclusion x (underlyingAction τ) h g

@[reassoc] theorem overAction_comm (δ : G →* Aut C)
    (hτ : ∀ g, (τ g).asIso.hom.left ≫ ν = ν ≫ (δ g).asIso.hom.left) (g : U) :
    (overAction x ν τ h g).asIso.hom.left ≫ inclusion x ≫ ν =
      (inclusion x ≫ ν) ≫ (δ g).asIso.hom.left := by
  simp only [Category.assoc, overAction_inclusion_assoc, hτ]

end Over
end ComponentDeck
end Langlands.Ngo.Hitchin
