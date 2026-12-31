import Langlands.Stabilization.Geometric.Descent.TwistProjection
import Langlands.Stabilization.Geometric.Descent.TwistLifting

/-! # Parameter twists and the singular Kottwitz group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.Endoscopy.LocalDuality
open Langlands.ProfiniteCohomology Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Langlands.Stabilization.Geometric.Descent.Parameter.Relative

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular
open Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)
  (hs : Function.Surjective (fundamentalGroupMap F (AlgebraicClosure F) I G hI hG i))

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "f" => dualCentreMap hI hG i
local notation "Q" => dualCentreRep hI ⧸ ambient f
local notation "D" => fixedDual (relativeAction hI hG i)
local notation "W" => kottwitzGroup hI hG i

omit [NumberField F] in
theorem character_surjective : Function.Surjective (character hI) := by
  intro χ
  exact ⟨ofLin (centreAction hI) χ.toAdditiveRight.toIntLinearMap, rfl⟩

theorem liftableAt_iff {H : Type} [Group H] (d : H →* Γ) (κ : D) :
    κ ∈ liftableAt hI hG i d ↔
      ∃ b : dualCentreRep hI, (projectClass hI hG i (quotient f b)).toMul = κ.val ∧
        ∀ g, (dualCentreRep hI).ρ (d g) b = b := by
  constructor
  · rintro ⟨χ, hχ, he⟩
    obtain ⟨b, rfl⟩ := character_surjective hI χ
    exact ⟨b, he, (character_fixed_iff hI d b).mp hχ⟩
  · rintro ⟨b, he, h⟩
    exact ⟨character hI b, (character_fixed_iff hI d b).mpr h, he⟩

include hs

theorem liftableAt_iff_fixed {H : Type} [Group H] (d : H →* Γ) {κ : D} {q : Q}
    (e : (projectClass hI hG i q).toMul = κ.val) :
    κ ∈ liftableAt hI hG i d ↔ HasFixedLift f d q := by
  rw [liftableAt_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨b, projectClass_injective hI hG i hs (congrArg Additive.ofMul (hb.trans e.symm)), h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, by rw [hb, e], h⟩

theorem mem_iff_twist (b : dualCentreRep hI) (κ : D)
    (e : (projectClass hI hG i (quotient f b)).toMul = κ.val) :
    κ ∈ W ↔ quotient f b ∈ twists f := by
  have hfix := (projectClass_fixed_iff hI hG i hs b).mp (e.symm ▸ κ.property)
  rw [mem_twists_iff_fixed_lifts f (map_injective hI hG i hs), and_iff_right hfix]
  constructor
  · rintro ⟨⟨_, hv⟩, hw⟩
    exact ⟨fun v => (liftableAt_iff_fixed hI hG i hs _ e).mp (Subgroup.mem_iInf.mp hv v),
      fun w => (liftableAt_iff_fixed hI hG i hs _ e).mp (Subgroup.mem_iInf.mp hw w)⟩
  · rintro ⟨hv, hw⟩
    refine ⟨⟨(liftableAt_iff hI hG i _ κ).mpr ⟨b, e, ?_⟩,
      Subgroup.mem_iInf.mpr fun v => (liftableAt_iff_fixed hI hG i hs _ e).mpr (hv v)⟩,
      Subgroup.mem_iInf.mpr fun w => (liftableAt_iff_fixed hI hG i hs _ e).mpr (hw w)⟩
    intro g
    change (dualCentreRep hI).ρ 1 b = b
    rw [map_one, Module.End.one_apply]

theorem exists_projection (k : twists f) :
    ∃ κ : W, (projectClass hI hG i k.val).toMul = κ.val.val := by
  obtain ⟨q, hq⟩ := k
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (ambient f) q
  let κ : D := ⟨_, (projectClass_fixed_iff hI hG i hs b).mpr (fixed_mod_ambient f hq)⟩
  exact ⟨⟨κ, (mem_iff_twist hI hG i hs b κ rfl).mpr hq⟩, rfl⟩

/-- Restriction of the projection to the twist subgroup. -/
def toKottwitz : twists f →+ Additive W where
  toFun k := Additive.ofMul (exists_projection hI hG i hs k).choose
  map_zero' := by
    apply congrArg Additive.ofMul
    apply Subtype.ext
    apply Subtype.ext
    exact (exists_projection hI hG i hs 0).choose_spec.symm.trans
      (congrArg Additive.toMul (map_zero (projectClass hI hG i)))
  map_add' k l := by
    apply congrArg Additive.ofMul
    apply Subtype.ext
    apply Subtype.ext
    refine (exists_projection hI hG i hs (k + l)).choose_spec.symm.trans ?_
    change (projectClass hI hG i (k.val + l.val)).toMul =
      (exists_projection hI hG i hs k).choose.val.val * (exists_projection hI hG i hs l).choose.val.val
    rw [map_add, ← (exists_projection hI hG i hs k).choose_spec,
      ← (exists_projection hI hG i hs l).choose_spec]
    rfl

theorem toKottwitz_apply (k : twists f) :
    (toKottwitz hI hG i hs k).toMul.val.val = (projectClass hI hG i k.val).toMul :=
  (exists_projection hI hG i hs k).choose_spec.symm

theorem toKottwitz_bijective : Function.Bijective (toKottwitz hI hG i hs) := by
  constructor
  · intro k l e
    apply Subtype.ext
    apply projectClass_injective hI hG i hs
    have h := congrArg (fun z : Additive W => z.toMul.val.val) e
    rw [toKottwitz_apply, toKottwitz_apply] at h
    exact congrArg Additive.ofMul h
  · intro x
    let κ := x.toMul
    obtain ⟨b, he, _⟩ := (liftableAt_iff hI hG i (1 : Unit →* Γ) κ.val).mp κ.property.1.1
    let k : twists f := ⟨_, (mem_iff_twist hI hG i hs b κ.val he).mp κ.property⟩
    exact ⟨k, congrArg Additive.ofMul (Subtype.ext (Subtype.ext
      ((toKottwitz_apply hI hG i hs k).trans he)) : (toKottwitz hI hG i hs k).toMul = κ)⟩

/-- The parameter twists identify with the Kottwitz group by restriction of characters. -/
def twistEquiv : twists f ≃+ Additive W :=
  AddEquiv.ofBijective (toKottwitz hI hG i hs) (toKottwitz_bijective hI hG i hs)

theorem twistEquiv_apply (k : twists f) :
    (twistEquiv hI hG i hs k).toMul.val.val = (projectClass hI hG i k.val).toMul :=
  toKottwitz_apply hI hG i hs k

theorem hasBoundary_iff (k : twists f) (c : DualCentreSha hG) :
    HasBoundary hI hG i (twistEquiv hI hG i hs k).toMul c ↔ Relates f k c := by
  constructor
  · rintro ⟨b, z, e, hc, hz⟩
    change (projectClass hI hG i (quotient f b)).toMul = _ at e
    rw [twistEquiv_apply] at e
    refine ⟨b, z, projectClass_injective hI hG i hs (congrArg Additive.ofMul e), hc, ?_⟩
    apply Elliptic.KerOneFiniteLevel.cocycles_ext
    intro g
    rw [val_push, val_boundary]
    exact hz g
  · rintro ⟨b, z, e, hc, hz⟩
    refine ⟨b, z, ?_, hc, fun g => ?_⟩
    · change (projectClass hI hG i (quotient f b)).toMul = _
      rw [twistEquiv_apply, e]
    · exact (val_push f z g).symm.trans (by rw [hz, val_boundary])

theorem connecting_iff (k : twists f) (c : DualCentreSha hG) :
    connecting f (map_injective hI hG i hs) k = c ↔
      HasBoundary hI hG i (twistEquiv hI hG i hs k).toMul c := by
  rw [hasBoundary_iff]
  exact ⟨fun e => e ▸ connects f (map_injective hI hG i hs) k,
    related_unique f (map_injective hI hG i hs) (connects f _ k)⟩

end Langlands.Stabilization.Geometric.Descent.Parameter.Relative
