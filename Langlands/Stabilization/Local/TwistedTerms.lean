import Langlands.Stabilization.Local.DualTwist
import Langlands.Stabilization.Local.WeilLocalization
import Mathlib.Topology.Algebra.Group.Quotient

/-! # The two dual torus quotients for twisted localization -/

noncomputable section

namespace Langlands.Stabilization.Local.TwistedTerms

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Multiplicative DualTwist

variable (D : BasedDatum) (θ : basedAutomorphisms D.datum D.base)

/-- Pointwise evaluation on the cocharacter lattice. -/
def evaluation : DualTorus D →* (D.Y → ℂˣ) where
  toFun t y := t (ofAdd y)
  map_one' := rfl
  map_mul' _ _ := rfl

scoped instance torusTopology : TopologicalSpace (DualTorus D) :=
  TopologicalSpace.induced (evaluation D) inferInstance

scoped instance torusGroup : IsTopologicalGroup (DualTorus D) :=
  isTopologicalGroup_induced (evaluation D)

scoped instance torusHausdorff : T2Space (DualTorus D) := by
  have he : Topology.IsEmbedding (evaluation D) :=
    ⟨⟨rfl⟩, fun _ _ h => MonoidHom.ext fun y => congrFun h y.toAdd⟩
  exact he.t2Space

theorem continuous_action (a : D.datum.Aut) : Continuous (dualAction D a) := by
  apply (continuous_induced_rng (f := evaluation D)).mpr
  exact continuous_pi fun y => (continuous_apply (a.coweightEquiv y)).comp
    (show Continuous (evaluation D) from continuous_induced_dom)

theorem neutral_eq :
    neutral D θ = (Subgroup.connectedComponentOfOne (difference D θ).ker).map
      (difference D θ).ker.subtype := by
  let K := (difference D θ).ker
  have h := induced_compose (g := evaluation D) (f := K.subtype) (tγ := inferInstance)
  apply Subgroup.ext
  intro t
  change _ ↔ ∃ y ∈ connectedComponent (1 : K), K.subtype y = t
  exact Iff.of_eq (congrArg (fun T : TopologicalSpace K =>
    ∃ y ∈ @connectedComponent K T 1, K.subtype y = t) h.symm)

scoped instance neutralClosed : IsClosed (neutral D θ : Set (DualTorus D)) := by
  have h : IsClosed ((difference D θ).ker : Set (DualTorus D)) := by
    have he : ((difference D θ).ker : Set (DualTorus D)) =
        {x | x = dualAction D θ.val x} := Set.ext fun x =>
      div_eq_one (a := x) (b := dualAction D θ.val x)
    rw [he]
    exact isClosed_eq continuous_id (continuous_action D θ.val)
  rw [neutral_eq]
  exact h.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

scoped instance centreNormal : (dualCentre D).Normal :=
  ⟨fun n hn g => by rwa [mul_comm g, mul_assoc, mul_inv_cancel, mul_one]⟩

abbrev First := DualTorus D ⧸ neutral D θ
abbrev Second := DualTorus D ⧸ dualCentre D

variable {Γ : Type*} [Group Γ] (σ : Γ →* D.datum.Aut)
  (hσ : ∀ g, Commute (σ g) θ.val)

include hσ in
theorem difference_action (g : Γ) (t : DualTorus D) :
    difference D θ (dualAction D (σ g) t) = dualAction D (σ g) (difference D θ t) := by
  change dualAction D (σ g) t / dualAction D θ.val (dualAction D (σ g) t) =
    dualAction D (σ g) (t / dualAction D θ.val t)
  refine Eq.trans ?_ (map_div (dualAction D (σ g)) t (dualAction D θ.val t)).symm
  have h := (hσ g).map (dualAction D)
  rw [show dualAction D θ.val (dualAction D (σ g) t) =
    dualAction D (σ g) (dualAction D θ.val t) from DFunLike.congr_fun h.eq.symm t]

include hσ in
theorem action_neutral (g : Γ) :
    neutral D θ ≤ (neutral D θ).comap (dualAction D (σ g)).toMonoidHom := by
  let K := (difference D θ).ker
  have hK (x : K) : dualAction D (σ g) x.val ∈ K := by
    change difference D θ _ = 1
    rw [difference_action D θ σ hσ, MonoidHom.mem_ker.mp x.property, map_one]
  let f : K → K := fun x => ⟨_, hK x⟩
  have hf : Continuous f :=
    ((continuous_action D (σ g)).comp continuous_subtype_val).subtype_mk hK
  rw [neutral_eq]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨f x, ?_, rfl⟩
  have h1 : f 1 = 1 := Subtype.ext (map_one (dualAction D (σ g)))
  have hm := hf.mapsTo_connectedComponent (1 : K)
  rw [h1] at hm
  exact hm hx

/-- Action on a quotient by an invariant subgroup of the dual torus. -/
def quotientAction (N : Subgroup (DualTorus D)) [N.Normal]
    (hN : ∀ g, N ≤ N.comap (dualAction D (σ g)).toMonoidHom) :
    Γ →* MulAut (DualTorus D ⧸ N) where
  toFun g := {
    toFun := QuotientGroup.map N N _ (hN g)
    invFun := QuotientGroup.map N N _ (hN g⁻¹)
    left_inv := by
      intro x
      obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective N x
      change QuotientGroup.mk' N (dualAction D (σ g⁻¹) (dualAction D (σ g) t)) = _
      rw [map_inv, map_inv, MulAut.inv_apply_self]
    right_inv := by
      intro x
      obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective N x
      change QuotientGroup.mk' N (dualAction D (σ g) (dualAction D (σ g⁻¹) t)) = _
      rw [map_inv, map_inv, MulAut.apply_inv_self]
    map_mul' := map_mul _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective N x
    change QuotientGroup.mk' N (dualAction D (σ 1) t) = _
    rw [map_one, map_one, MulAut.one_apply]
    rfl
  map_mul' g k := by
    apply MulEquiv.ext
    intro x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective N x
    change QuotientGroup.mk' N (dualAction D (σ (g * k)) t) = _
    rw [map_mul, map_mul]
    rfl

/-- The complex with differential induced by `1 - θ` and torus Galois action `σ`. -/
def terms (hσ : ∀ g, Commute (σ g) θ.val) :
    WeilLocalization.Terms Γ (First D θ) (Second D) where
  first := quotientAction D σ (neutral D θ) (action_neutral D θ σ hσ)
  second := quotientAction D σ (dualCentre D) fun g t ht =>
    (dualAction_mem_dualCentre_iff D (σ g) t).mpr ht
  d := (QuotientGroup.mk' (dualCentre D)).comp (reduced D θ)
  equivariant := by
    intro g x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (neutral D θ) x
    exact congrArg (QuotientGroup.mk' (dualCentre D)) (difference_action D θ σ hσ g t)

end Langlands.Stabilization.Local.TwistedTerms
