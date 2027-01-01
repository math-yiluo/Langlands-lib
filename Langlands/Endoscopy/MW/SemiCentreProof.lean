import Langlands.Endoscopy.MW.SemiCentre
import Langlands.Endoscopy.MW.SemiPinProof

/-! # Transport of the twisted centre by a semilinear pinned comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

namespace CentralFibre
open private points_trans points_inner from Langlands.Endoscopy.MW.CentralTransportProof

variable {k : Type u} [Field k] {G H J : GroupScheme (Spec (CommRingCat.of k))}
  {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
  {f : rationalPoints G ≃* rationalPoints H} {g : rationalPoints H ≃* rationalPoints J}
  {F : rationalPoints G → rationalPoints H} {D : rationalPoints H → rationalPoints J}

theorem TwoSided.comp (hF : TwoSided α β f F) (hD : TwoSided β φ g D) :
    TwoSided α φ (f.trans g) (D ∘ F) := by
  intro x y
  simp only [Function.comp_apply, MulEquiv.trans_apply, (hF x y).1, (hF x y).2,
    (hD (f x) (F y)).1, (hD (F x) (f y)).2, and_self]

theorem TwoSided.injective (hF : TwoSided α β f F) : Function.Injective F := by
  intro x y h
  have hx := (hF x 1).1
  have hy := (hF y 1).1
  rw [mul_one, h] at hx
  rw [mul_one] at hy
  exact f.injective (mul_right_cancel (hx.symm.trans hy))

theorem TwoSided.twisted (hF : TwoSided α β f F) (v x : rationalPoints G) :
    F (v * x * (rationalPoints.mapEquiv α v)⁻¹) =
      f v * F x * (rationalPoints.mapEquiv β (f v))⁻¹ := by
  rw [← map_inv, (hF _ _).2, (hF _ _).1, map_inv, map_inv]

theorem TwoSided.adjoint (hF : TwoSided α β f F) (x : rationalPoints G) :
    (rationalPoints.mapEquiv (adjointAt α x)).trans f =
      f.trans (rationalPoints.mapEquiv (adjointAt β (F x))) := by
  apply MulEquiv.ext
  intro y
  simp only [MulEquiv.trans_apply, adjointAt, points_trans, points_inner]
  symm
  rw [mul_inv_eq_iff_eq_mul, ← (hF _ _).1, ← (hF _ _).2, inv_mul_cancel_right]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {p : SplitPinning G} {q : SplitPinning H} {σ : k ≃+* k}

theorem Represents.unique {c d : Centre p α → Centre q β}
    (hc : Represents p q α β F c) (hd : Represents p q α β F d) : c = d := by
  funext z
  refine Quot.inductionOn z fun x => ?_
  obtain ⟨y, hy, ey⟩ := hc x
  obtain ⟨w, hw, ew⟩ := hd x
  exact ey.trans ((congrArg classOf (Subtype.ext (hy.trans hw.symm))).trans ew.symm)

theorem Represents.comp [IsAffineHom J.X.hom] {r : SplitPinning J}
    {a : Centre p α → Centre q β} {b : Centre q β → Centre r φ}
    (ha : Represents p q α β F a) (hb : Represents q r β φ D b) :
    Represents p r α φ (D ∘ F) (b ∘ a) := by
  intro x
  obtain ⟨y, hy, ey⟩ := ha x
  obtain ⟨z, hz, ez⟩ := hb y
  exact ⟨z, hz.trans (congrArg D hy), (congrArg b ey).trans ez⟩

theorem Represents.central {c : Centre p α → Centre q β} (hc : Represents p q α β F c)
    (z : Subgroup.center (rationalPoints H)) :
    Represents p q α β (fun x => z.val * F x * (rationalPoints.mapEquiv β z.val)⁻¹) c := by
  intro x
  obtain ⟨y, hy, ey⟩ := hc x
  let t := translate (difference (rationalPoints.mapEquiv β) z) y
  have ht : t.val = z.val * y.val * (rationalPoints.mapEquiv β z.val)⁻¹ := by
    change z.val / (rationalPoints.mapEquiv β z.val) * y.val = _
    rw [div_eq_mul_inv, mul_assoc, mul_assoc]
    exact congrArg (z.val * ·) ((Subgroup.mem_center_iff.mp
      ((Subgroup.centerCongr (rationalPoints.mapEquiv β) z)⁻¹).property y.val).symm)
  refine ⟨t, by rw [ht, hy], ey.trans ?_⟩
  exact (class_eq _ _).mpr ⟨z, ht.symm⟩

variable [IsAlgClosed k] [LocallyOfFiniteType H.X.hom]

theorem correction_central (hf : SemiPin p q σ f) (v : rationalPoints H)
    (hv : SemiPin p q σ (f.trans (rationalPoints.mapEquiv (H.innerIso v)))) :
    v ∈ Subgroup.center (rationalPoints H) := by
  obtain ⟨a, ha⟩ := (hf.cancel _).mp hv
  have h := congrArg SplitPinning.Iso.groupIso (pinned_rigid q a)
  rw [ha, pinningProjection.inner] at h
  change H.innerIso v = (q.basedRootDatumAutLift 1).asIso at h
  rw [map_one] at h
  refine Subgroup.mem_center_iff.mpr fun y => ?_
  have he := (points_inner v y).symm
  rw [h, mul_inv_eq_iff_eq_mul] at he
  change _ = (y ≫ 𝟙 H.X) * v at he
  rw [Category.comp_id] at he
  exact he.symm

variable [LocallyOfFiniteType G.X.hom]

private def send (hf : SemiPin p q σ f) (hF : TwoSided α β f F) (x : Origins p α) :
    Origins q β := by
  refine ⟨F x.val, (fibre_iff q β _).mpr ?_⟩
  apply (hf.cancel _).mp
  rw [← hF.adjoint]
  obtain ⟨a, ha⟩ := (fibre_iff p α _).mp x.property
  rw [← ha]
  exact hf.pre a

private theorem send_bijective (hf : SemiPin p q σ f) (hF : TwoSided α β f F) :
    Function.Bijective (send hf hF) := by
  constructor
  · exact fun _ _ h => Subtype.ext (hF.injective (congrArg Subtype.val h))
  · intro y
    obtain ⟨x⟩ := exists_fibre p α
    obtain ⟨z, hz⟩ := (Subgroup.centerCongr f).surjective (ratio y (send hf hF x))
    refine ⟨translate z x, Subtype.ext ?_⟩
    change F (z.val * x.val) = y.val
    rw [(hF _ _).1]
    change (Subgroup.centerCongr f z).val * (send hf hF x).val = y.val
    rw [hz]
    exact inv_mul_cancel_right _ _

private theorem related_send (hf : SemiPin p q σ f) (hF : TwoSided α β f F)
    (x y : Origins p α) : Related _ _ x y ↔ Related _ _ (send hf hF x) (send hf hF y) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨Subgroup.centerCongr f z, (hF.twisted _ _).symm.trans (congrArg F hz)⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (Subgroup.centerCongr f).surjective z
    exact ⟨w, hF.injective ((hF.twisted _ _).trans hz)⟩

end CentralFibre
open CentralFibre

theorem semiCentre : SemiCentreStatement.{u} := by
  intro k _ _ G H _ _ _ _ p q σ α β f F hf hF
  let e := Equiv.ofBijective (send hf hF) (send_bijective hf hF)
  let c : Centre p α ≃ Centre q β := Quot.congr e (related_send hf hF)
  have hc : Represents p q α β F c := fun x => ⟨e x, rfl, rfl⟩
  refine ⟨⟨e, fun _ => rfl⟩, ⟨c, hc, fun d hd => Equiv.ext (congrFun (hd.unique hc))⟩, ?_⟩
  intro v hv
  have hz := correction_central hf v hv
  exact ⟨hz, fun _ h => h.central ⟨v, hz⟩⟩

end Langlands.Endoscopy.MW
