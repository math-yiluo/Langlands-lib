import Langlands.Endoscopy.Weighted.DualCenterCoordinates
import Langlands.Endoscopy.DualCentreProof
import Langlands.Endoscopy.DualRootDatum
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Dual centres for the comparison of splitting-field characters -/

noncomputable section

namespace Langlands.Stabilization.Local.DualTwist

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Multiplicative

universe u v w

variable (D : BasedDatum) (θ : basedAutomorphisms D.datum D.base)

/-- The endomorphism `1 - θ` in multiplicative coordinates. -/
def difference : DualTorus D →* DualTorus D :=
  (MonoidHom.id _) / (dualAction D θ.val).toMonoidHom

/-- The connected fixed torus. -/
def neutral := dualNeutral D (difference D θ).ker

theorem neutral_le : neutral D θ ≤ (difference D θ).ker := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

instance neutral_normal : (neutral D θ).Normal := by
  exact ⟨fun n hn g => by rwa [mul_comm g, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- Projection to the quotient of the dual torus by its connected fixed torus. -/
abbrev project := QuotientGroup.mk' (neutral D θ)

/-- The group `Û` in X.7.5. -/
def U := (dualCentre D).map (project D θ)

/-- Image of the fixed centre, allowing disconnected fixed points. -/
def ambiguity := (dualCentre D ⊓ (difference D θ).ker).map (project D θ)

/-- `1 - θ` on the quotient, retaining central values. -/
def reduced := QuotientGroup.lift (neutral D θ) (difference D θ) (neutral_le D θ)

/-- Coordinates dual to the fundamental weights of the simply connected dual group. -/
abbrev ScTorus := D.simple → ℂˣ

/-- Map to the ambient torus. The simple coroots of the dual datum are
precisely the simple roots of `D`. -/
def scProjection : ScTorus D →* DualTorus D := by
  letI := Fintype.ofFinite D.simple
  exact {
    toFun := fun t => {
      toFun := fun y => ∏ i : D.simple, t i ^ (D.datum.toLinearMap (D.datum.root i) y.toAdd)
      map_one' := by simp
      map_mul' := by intros; simp only [toAdd_mul, map_add, zpow_add, Finset.prod_mul_distrib] }
    map_one' := by ext; simp
    map_mul' := by
      intro t s
      apply MonoidHom.ext
      intro y
      simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, MonoidHom.mul_apply]
      rfl }

/-- Permutation induced on the simple roots. -/
def perm : Equiv.Perm D.simple := θ.val.indexEquiv.subtypeEquiv θ.property

/-- Pinned action in simple coroot coordinates. -/
def scAction : ScTorus D →* ScTorus D where
  toFun t i := t ((perm D θ).symm i)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem equivariant (t : ScTorus D) :
    scProjection D (scAction D θ t) = dualAction D θ.val (scProjection D t) := by
  let := Fintype.ofFinite D.simple
  apply MonoidHom.ext
  intro y
  change (∏ i : D.simple, t ((perm D θ).symm i) ^ (D.datum.toLinearMap (D.datum.root i) y.toAdd)) =
    ∏ i : D.simple, t i ^ (D.datum.toLinearMap (D.datum.root i) (θ.val.coweightMap y.toAdd))
  symm
  refine Fintype.prod_equiv (perm D θ) _ _ fun i => ?_
  rw [Equiv.symm_apply_apply]
  have h := LinearMap.congr_fun (θ.val.toHom.weight_coweight_transpose_apply _ _ y.toAdd)
    (D.datum.root i)
  change D.datum.toLinearMap (θ.val.weightMap (D.datum.root i)) y.toAdd =
    D.datum.toLinearMap (D.datum.root i) (θ.val.coweightMap y.toAdd) at h
  rw [RootPairing.Hom.root_weightMap_apply] at h
  rw [← h]
  rfl

/-- The centre in simply connected coordinates, cut out by the dual roots. -/
def scCentre := (dualCentre D).comap (scProjection D)

/-- The two coordinates of the relation in the presentation of `Z(M̂♯)`. -/
def relation : scCentre D →* U D θ × scCentre D where
  toFun z := (⟨project D θ (scProjection D z.val), ⟨_, z.property, rfl⟩⟩,
    ⟨z.val / scAction D θ z.val, by
      change scProjection D _ ∈ dualCentre D
      rw [map_div, equivariant]
      exact (dualCentre D).div_mem z.property
        ((dualAction_mem_dualCentre_iff D θ.val _).mpr z.property)⟩)
  map_one' := by apply Prod.ext <;> apply Subtype.ext <;> simp
  map_mul' := by intros; apply Prod.ext <;> apply Subtype.ext <;> simp [div_mul_div_comm]

instance relation_normal : (relation D θ).range.Normal := by
  exact ⟨fun n hn g => by rwa [mul_comm g, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- The dual sharp centre in the presentation following I.2.7 (2). -/
abbrev Sharp := (U D θ × scCentre D) ⧸ (relation D θ).range

/-- The map `u ↦ [(u, 1)]` used to compare characters. -/
def sharp : U D θ →* Sharp D θ :=
  (QuotientGroup.mk' (relation D θ).range).comp (MonoidHom.inl _ _)

/-- The finite ambiguity of the splitting character and its detection in the sharp centre. -/
def Statement : Prop :=
  ∀ (M : BasedDatum.{u,v,w}) (a : basedAutomorphisms M.datum M.base),
    Finite (ambiguity M a) ∧
    (∀ u : U M a, u.val ∈ ambiguity M a ↔ reduced M a u.val = 1) ∧
    (∀ t : ScTorus M, scAction M a t = t → scProjection M t ∈ neutral M a) ∧
    (∀ z : scCentre M, relation M a z = 1 ↔ scAction M a z.val = z.val) ∧
    Function.Injective (sharp M a) ∧
    ∀ (W : Type*) [Group W] (χ ψ : W →* U M a),
      ((∀ w, reduced M a (χ w).val = reduced M a (ψ w).val) →
        ∀ w, (χ w / ψ w).val ∈ ambiguity M a) ∧
      (∀ I : Subgroup W, (∀ i ∈ I, sharp M a (χ i) = 1) ↔ I ≤ χ.ker) ∧
      (∀ H : Subgroup W, (∀ h ∈ H, sharp M a (χ h) = sharp M a (ψ h)) ↔
        ∀ h ∈ H, χ h = ψ h)

end Langlands.Stabilization.Local.DualTwist
