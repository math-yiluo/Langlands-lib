import Langlands.Stabilization.Geometric.Descent.PureTransportLocal
import Langlands.Stabilization.Geometric.DerivedImageRealPlacesStatement

/-! # Restricting pure cocycles and comparing projected classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

universe u

variable {F K : Type u} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  {A : Component F} {p q r : Cochain A}

/-- Cohomology before projection into the ambient group. -/
def Equivalent (p q : Cochain A) : Prop :=
  ∃ z : barSpec F ⟶ A.sc.X, ∀ σ, z * p σ = q σ * (galArrow σ ≫ z)

theorem equivalent_refl (p : Cochain A) : Equivalent p p :=
  ⟨1, fun σ => by rw [one_mul, MonObj.comp_one, mul_one]⟩

theorem Equivalent.symm (h : Equivalent p q) : Equivalent q p := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z⁻¹, fun σ => ?_⟩
  rw [GrpObj.comp_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_inv_cancel_right]

theorem Equivalent.trans (h : Equivalent p q) (h' : Equivalent q r) : Equivalent p r := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  refine ⟨y * x, fun σ => ?_⟩
  rw [MonObj.comp_mul, mul_assoc, hx, ← mul_assoc, hy, mul_assoc]

theorem Equivalent.same (h : Equivalent p q) : Frame.SameImage A p q := by
  obtain ⟨z, hz⟩ := h
  refine ⟨A.project z, fun σ => ?_⟩
  have h := congrArg (fun x => A.project x) (hz σ)
  simp only [Component.project, MonObj.mul_comp, Category.assoc] at h
  exact ((eq_mul_inv_iff_mul_eq).mpr h.symm)

theorem same_refl (p : Cochain A) : Frame.SameImage A p p := (equivalent_refl p).same

theorem same_symm (h : Frame.SameImage A p q) : Frame.SameImage A q p := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z⁻¹, fun σ => ?_⟩
  rw [hz, GrpObj.comp_inv]
  group

theorem same_trans (h : Frame.SameImage A p q) (h' : Frame.SameImage A q r) :
    Frame.SameImage A p r := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  refine ⟨y * x, fun σ => ?_⟩
  rw [hy, hx, MonObj.comp_mul, mul_inv_rev]
  simp only [mul_assoc]

local notation "bFK" => algebraBaseMap F K
local notation "pointsFK" => baseChangePointsEquiv bFK

variable (c : ClosureMap F K)

/-- Restriction to a chosen extension, in the actual base-changed cover. -/
def restriction (c : ClosureMap F K) (p : Cochain A) : Cochain (baseComponent A K) :=
  fun σ => (pointsFK A.sc (barSpec K)).symm (c.embed ≫ p (c.res σ))

theorem restriction_matches (p : Cochain A) : Matches c p (restriction c p) :=
  fun _ => MulEquiv.apply_symm_apply _ _

theorem restriction_neutral (A : Component F) :
    restriction c (A := A) (fun _ => 1) = fun _ => 1 := by
  funext σ
  rw [restriction, MonObj.comp_one, map_one]

theorem restriction_cocycle (hp : Frame.IsCocycle A p) :
    Frame.IsCocycle (baseComponent A K) (restriction c p) := by
  refine ⟨(hp.1.comp_continuous c.res.continuous).comp
    (fun z => (pointsFK A.sc (barSpec K)).symm (c.embed ≫ z)), fun σ τ => ?_⟩
  apply (pointsFK A.sc (barSpec K)).injective
  rw [restriction_matches c p, map_mul c.res, map_mul, restriction_matches c p,
    baseChangePointsEquiv_naturality, restriction_matches c p, hp.2,
    MonObj.comp_mul, ← Category.assoc, ← c.commutes, Category.assoc]

theorem related_iff : Related c p q ↔ Equivalent (restriction c p) (restriction c q) := by
  let e := pointsFK A.sc (barSpec K)
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨e.symm x, fun σ => ?_⟩
    apply (pointsFK A.sc (barSpec K)).injective
    rw [map_mul, map_mul, restriction_matches, restriction_matches, baseChangePointsEquiv_naturality]
    simp only [e, MulEquiv.apply_symm_apply, hx]
  · rintro ⟨x, hx⟩
    refine ⟨e x, fun σ => ?_⟩
    have h := congrArg (pointsFK A.sc (barSpec K)) (hx σ)
    rw [map_mul, map_mul, restriction_matches, restriction_matches, baseChangePointsEquiv_naturality] at h
    exact h

theorem same_restriction_iff :
    Frame.SameImage (baseComponent A K) (restriction c p) (restriction c q) ↔
      ∃ x : (Over.map bFK).obj (barSpec K) ⟶ A.G.X, ∀ σ : Field.absoluteGaloisGroup K,
        c.embed ≫ A.project (q (c.res σ)) =
          x * (c.embed ≫ A.project (p (c.res σ))) * ((Over.map bFK).map (galArrow σ) ≫ x)⁻¹ := by
  let e := pointsFK A.G (barSpec K)
  have proj (p : Cochain A) (σ : Field.absoluteGaloisGroup K) :
      pointsFK A.G (barSpec K) ((baseComponent A K).project (restriction c p σ)) =
        c.embed ≫ A.project (p (c.res σ)) := by
    rw [change_project, restriction_matches, Component.project, Category.assoc]
    rfl
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨e x, fun σ => ?_⟩
    have h := congrArg (pointsFK A.G (barSpec K)) (hx σ)
    rw [map_mul, map_mul, map_inv, proj, proj, baseChangePointsEquiv_naturality] at h
    exact h
  · rintro ⟨x, hx⟩
    refine ⟨e.symm x, fun σ => ?_⟩
    apply (pointsFK A.G (barSpec K)).injective
    rw [map_mul, map_mul, map_inv, proj, proj, baseChangePointsEquiv_naturality]
    simp only [e, MulEquiv.apply_symm_apply, hx]

theorem same_restriction (h : Frame.SameImage A p q) :
    Frame.SameImage (baseComponent A K) (restriction c p) (restriction c q) := by
  apply (same_restriction_iff c).mpr
  obtain ⟨z, hz⟩ := h
  refine ⟨c.embed ≫ z, fun σ => ?_⟩
  rw [hz, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc, ← c.commutes, Category.assoc]

section NumberField

variable {k : Type} [Field k] [NumberField k] {B : Component k}
  (b : ∀ v : Place k, ClosureMap k (AtPlace k v))

theorem same_of_real (hd : DerivedImageRealPlacesStatement)
    (hB : IsDerivedSubgroup (B.π ≫ B.d)) {p q : Cochain B}
    (hp : Frame.IsCocycle B p) (hq : Frame.IsCocycle B q)
    (h : ∀ w : NumberField.InfinitePlace k, w.IsReal →
      Frame.SameImage (baseComponent B (AtPlace k (.inl w)))
        (restriction (b (.inl w)) p) (restriction (b (.inl w)) q)) :
    Frame.SameImage B p q :=
  hd k B.G B.sc (B.π ≫ B.d) B.reductive hB B.cover.isSimplyConnected
    p q hp.1 hq.1 hp.2 hq.2 (fun w _ => b (.inl w))
    (fun w hw => (same_restriction_iff (b (.inl w))).mp (h w hw))

end NumberField
end Langlands.Stabilization.Geometric.Descent.PureFamily
