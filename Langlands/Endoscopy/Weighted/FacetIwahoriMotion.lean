import Langlands.Endoscopy.Weighted.FacetHeckeFormula
import Langlands.Endoscopy.Weighted.FacetSubsystemMotion
import Langlands.Endoscopy.Weighted.FacetWeightImageProof

/-! # The action on positions and uniqueness of lifted Iwahori–Weyl motions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v z l : ToralPoint D ℚ} {w : D.X ≃ₗ[ℤ] D.X}

theorem toralMotion_apply (w : D.X ≃ₗ[ℤ] D.X) (v : ToralPoint D ℚ) (χ : D.X) :
    toralMotion w v χ = v (w.symm χ) := rfl

theorem weylMotion_apply (v₀ : ToralPoint D ℚ) (w : D.X ≃ₗ[ℤ] D.X) (v : ToralPoint D ℚ) :
    weylMotion v₀ w v = v₀ + toralMotion w (v - v₀) := by
  change v₀ + toralMotion w (-v₀ + v) = _
  rw [add_comm (-v₀), sub_eq_add_neg]

theorem toralMotion_central (hw : w ∈ leviWeyl D R)
    (hz : ∀ a : R, z (D.datum.root a) = 0) : toralMotion w z = z := by
  have fixes {f : D.X ≃ₗ[ℤ] D.X} (hf : f ∈ leviWeyl D R) : ∀ χ, z (f χ) = z χ := by
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      obtain ⟨a, ha, rfl⟩ := hf
      intro χ
      rw [RootPairing.reflection_apply, map_sub, map_smul, hz ⟨a, ha⟩, smul_zero, sub_zero]
    | one => exact fun _ => rfl
    | mul a b _ _ ha hb => exact fun χ => (ha (b χ)).trans (hb χ)
    | inv a _ ha =>
      intro χ
      change z (a.symm χ) = z χ
      simpa only [LinearEquiv.apply_symm_apply] using (ha (a.symm χ)).symm
  exact LinearMap.ext (fixes ((leviWeyl D R).inv_mem hw))

namespace Transport

theorem RationalDirection.sub (hl : t.RationalDirection l) (hz : t.RationalDirection z) :
    t.RationalDirection (l - z) := by
  intro τ χ
  simp only [LinearMap.sub_apply, hl τ χ, hz τ χ]

theorem RationalDirection.add (hl : t.RationalDirection l) (hz : t.RationalDirection z) :
    t.RationalDirection (l + z) := by
  intro τ χ
  simp only [LinearMap.add_apply, hl τ χ, hz τ χ]

theorem symm_mem_linearWeyl (hw : w ∈ t.linearWeyl) : w.symm ∈ t.linearWeyl := by
  refine ⟨(leviWeyl D R).inv_mem hw.1, fun z => ?_⟩
  have h := (hw.2 (toralMotion w.symm z)).symm
  have he : toralMotion w (toralMotion w.symm z) = z := by
    ext χ
    simp [toralMotion_apply]
  rwa [he] at h

theorem position_perm_of_fixed_outside {n : Equiv.Perm (ToralPoint D ℚ)}
    (hn : ∀ v, ¬t.Position v → n v = v) (hv : t.Position v) : t.Position (n v) := by
  by_contra h
  exact h ((n.injective (hn _ h)).symm ▸ hv)

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {g : rationalPoints C.G}

/-- The displacement between positions agrees on roots with an invariant direction. -/
theorem Chart.Realizes.exists_direction_sub (ht : C.Realizes t) (hv : t.Position v)
    (h₀ : t.Position v₀) : ∃ l, t.RationalDirection l ∧
      ∀ a : R, l (D.datum.root a) = (v - v₀) (D.datum.root a) := by
  classical
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let := Fintype.ofFinite H
  let c : ToralPoint D ℚ :=
    ∑ g : H, (Fintype.card H : ℚ)⁻¹ • (v - v₀).comp (g.val : D.X ≃ₗ[ℤ] D.X).toLinearMap
  have hc (x : D.X) : c x = ∑ g : H, (Fintype.card H : ℚ)⁻¹ * (v - v₀) (g.val x) := by
    simp [c]
  refine ⟨c, ?_, ?_⟩
  · intro τ χ
    have hmem : t.weight τ ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact ⟨τ, rfl⟩
    rw [hc, hc]
    exact Equiv.sum_comp (Equiv.mulRight (⟨t.weight τ, hmem⟩ : H))
      (fun g : H => (Fintype.card H : ℚ)⁻¹ * (v - v₀) (g.val χ))
  · intro a
    have he (g : H) : (v - v₀) (g.val (D.datum.root a)) = (v - v₀) (D.datum.root a) := by
      have hg : g.val ∈ (H : Set (D.X ≃ₗ[ℤ] D.X)) := g.property
      rw [hH] at hg
      obtain ⟨τ, hτ⟩ := hg
      rw [← hτ, t.root, LinearMap.sub_apply, LinearMap.sub_apply]
      linarith [hv τ a, h₀ τ a]
    rw [hc]
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    rw [mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

/-- The extra central coordinates of a position contribute no displacement. -/
theorem Chart.Realizes.weyl_displacement (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hw : w ∈ t.linearWeyl) (hv : t.Position v) :
    t.RationalDirection (weylMotion v₀ w v - v) := by
  obtain ⟨c, hc, he⟩ := ht.exists_direction_sub hv h₀
  have hz := toralMotion_central (z := v - v₀ - c) hw.1 (fun a => by
    rw [LinearMap.sub_apply, he, sub_self])
  rw [map_sub] at hz
  have h : weylMotion v₀ w v - v = toralMotion w c - c := by
    rw [weylMotion_apply, sub_eq_iff_eq_add.mp hz]
    abel
  rw [h]
  exact ((hw.2 c).mpr hc).sub hc

theorem Chart.Realizes.position_weylMotion (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hw : w ∈ t.linearWeyl) (hv : t.Position v) : t.Position (weylMotion v₀ w v) := by
  simpa using SubsystemMotion.position_add hv (ht.weyl_displacement h₀ hw hv)

omit [Finite k] in
/-- A permutation in the reduced group is the identity off the positions. -/
theorem Transport.iwahoriWeyl_fixed_outside {n : Equiv.Perm (ToralPoint D ℚ)}
    (hn : n ∈ t.iwahoriWeyl v₀) : ∀ v, ¬t.Position v → n v = v := by
  induction hn using Subgroup.closure_induction with
  | mem n hn => exact hn.1
  | one => exact fun _ _ => rfl
  | mul a b _ _ ha hb => exact fun v hv => (congrArg a (hb v hv)).trans (ha v hv)
  | inv a _ ha => exact fun v hv => a.symm_apply_eq.mpr (ha v hv).symm

omit [Finite k] in
/-- Every common motion preserves the position equations. -/
theorem Transport.position_iwahoriWeyl (n : t.iwahoriWeyl v₀) (hv : t.Position v) :
    t.Position (n.val v) :=
  Transport.position_perm_of_fixed_outside (Transport.iwahoriWeyl_fixed_outside n.property) hv

/-- Restrict the common Iwahori–Weyl action to the positions. -/
def Transport.positionAction (t : Transport R k) (v₀ : ToralPoint D ℚ) :
    t.iwahoriWeyl v₀ →* Equiv.Perm {v // t.Position v} where
  toFun n :=
    { toFun := fun v => ⟨n.val v.val, Transport.position_iwahoriWeyl n v.property⟩
      invFun := fun v => ⟨(n⁻¹).val v.val, Transport.position_iwahoriWeyl n⁻¹ v.property⟩
      left_inv := fun v => Subtype.ext (n.val.symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext (n.val.apply_symm_apply v.val) }
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

omit [Finite k] in
@[simp] theorem Transport.positionAction_apply (n : t.iwahoriWeyl v₀) (v : {v // t.Position v}) :
    (t.positionAction v₀ n v).val = n.val v.val := rfl

omit [Finite k] in
theorem Transport.positionAction_injective (t : Transport R k) (v₀ : ToralPoint D ℚ) :
    Function.Injective (t.positionAction v₀) := by
  intro n m h
  apply Subtype.ext
  apply Equiv.ext
  intro v
  by_cases hv : t.Position v
  · exact congrArg (fun e : Equiv.Perm {v // t.Position v} => (e ⟨v, hv⟩).val) h
  · rw [Transport.iwahoriWeyl_fixed_outside n.property _ hv,
      Transport.iwahoriWeyl_fixed_outside m.property _ hv]

omit [Finite k] in
/-- Positions are closed under rational affine combinations. -/
theorem Transport.Position.affine (hv : t.Position v) (hz : t.Position z) (s : ℚ) :
    t.Position (v + s • (z - v)) := by
  intro τ a
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  rw [eq_sub_of_add_eq (hv τ a), eq_sub_of_add_eq (hz τ a)]
  ring

omit [Finite k] in
private theorem affine_of_mem_iwahoriWeyl {n : Equiv.Perm (ToralPoint D ℚ)}
    (hn : n ∈ t.iwahoriWeyl v₀) : ∀ v z, t.Position v → t.Position z → ∀ s : ℚ,
      n (v + s • (z - v)) = n v + s • (n z - n v) := by
  induction hn using Subgroup.closure_induction with
  | mem n hn =>
    obtain ⟨-, w, -, l, -, he⟩ := hn
    intro v z hv hz s
    rw [he _ (hv.affine hz s), he _ hv, he _ hz]
    simp only [weylMotion_apply, map_add, map_sub, map_smul, smul_sub, smul_add]
    abel
  | one => exact fun _ _ _ _ _ => rfl
  | mul a b _ hb ha' hb' =>
    intro v z hv hz s
    change a (b _) = _
    rw [hb' _ _ hv hz s]
    exact ha' _ _ (Transport.position_iwahoriWeyl (v₀ := v₀) ⟨b, hb⟩ hv)
      (Transport.position_iwahoriWeyl (v₀ := v₀) ⟨b, hb⟩ hz) s
  | inv a ha ha' =>
    intro v z hv hz s
    have hv' : t.Position (a.symm v) := Transport.position_iwahoriWeyl
      (⟨a, ha⟩ : t.iwahoriWeyl v₀)⁻¹ hv
    have hz' : t.Position (a.symm z) := Transport.position_iwahoriWeyl
      (⟨a, ha⟩ : t.iwahoriWeyl v₀)⁻¹ hz
    change a.symm _ = a.symm v + s • (a.symm z - a.symm v)
    rw [Equiv.symm_apply_eq, ha' _ _ hv' hz', Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [Finite k] in
/-- Each common permutation acts affinely on the positions. -/
theorem Transport.iwahoriWeyl_affine (n : t.iwahoriWeyl v₀) (hv : t.Position v)
    (hz : t.Position z) (s : ℚ) : n.val (v + s • (z - v)) = n.val v + s • (n.val z - n.val v) :=
  affine_of_mem_iwahoriWeyl n.property v z hv hz s

/-- All displacements of common motions are invariant on the full character lattice. -/
theorem Chart.Realizes.iwahoriWeyl_displacement (ht : C.Realizes t) (h₀ : t.Position v₀)
    {n : Equiv.Perm (ToralPoint D ℚ)} (hn : n ∈ t.iwahoriWeyl v₀) :
    ∀ v, t.Position v → t.RationalDirection (n v - v) := by
  induction hn using Subgroup.closure_induction with
  | mem n hn =>
    obtain ⟨-, w, hw, l, hl, he⟩ := hn
    intro v hv
    rw [he v hv, add_sub_right_comm]
    exact (ht.weyl_displacement h₀ hw hv).add hl.1
  | one => intro v _ τ χ; simp
  | mul a b _ hb ha' hb' =>
    intro v hv
    have hv' := Transport.position_iwahoriWeyl (v₀ := v₀) ⟨b, hb⟩ hv
    change t.RationalDirection (a (b v) - v)
    simpa only [sub_add_sub_cancel] using (ha' (b v) hv').add (hb' v hv)
  | inv a ha ha' =>
    intro v hv
    have hv' := Transport.position_iwahoriWeyl (v₀ := v₀) (⟨a, ha⟩ : t.iwahoriWeyl v₀)⁻¹ hv
    have h := ha' (a.symm v) hv'
    rw [Equiv.apply_symm_apply] at h
    change t.RationalDirection (a.symm v - v)
    rw [← neg_sub v (a.symm v)]
    intro τ χ
    rw [LinearMap.neg_apply, h τ χ, LinearMap.neg_apply]

/-- Among invariant displacements, the geometric filtration and character heights
of a rational element determine its target. -/
theorem Chart.Carries.target_eq {v' : ToralPoint D ℚ} (hg : C.Carries v z g)
    (hg' : C.Carries v v' g) (ht : C.Realizes t) (h : t.RationalDirection (z - v')) :
    z = v' := by
  have hh := hg.symm.trans hg'
  rw [mul_inv_cancel] at hh
  apply sub_eq_zero.mp
  refine SubsystemMotion.eq_zero_of_invariant C ht _ ?_ h ?_
  · intro a
    have he : ∀ d X, C.splitBound v' d X ↔ C.splitBound z d X := by
      intro d X
      have hb : C.splitBound v' d (C.geometricAdjoint 1 X) ↔ C.splitBound z d X := hh.bounds d X
      rwa [map_one, Module.End.one_apply] at hb
    rw [LinearMap.sub_apply, (C.splitBound_eq_iff.mp he a), sub_self]
  · intro χ
    have he := hh.height χ
    rw [valuationHeight_one, AddMonoidHom.zero_apply, ← neg_sub z v', LinearMap.neg_apply,
      Rat.cast_neg] at he
    have he' := neg_eq_zero.mp he.symm
    exact_mod_cast he'

/-- A lift fixing a position forces its permutation to fix that position. -/
theorem Chart.Lifts.apply_eq_of_fixes {n : t.iwahoriWeyl v₀} (hn : C.Lifts t n g)
    (ht : C.Realizes t) (h₀ : t.Position v₀) (hv : t.Position v) (hg : C.Fixes v g) :
    n.val v = v :=
  (hn v hv).target_eq (Chart.carries_self_iff.mpr hg) ht
    (ht.iwahoriWeyl_displacement h₀ n.property v hv)

/-- A rational element, even without a normalizer hypothesis, lifts at most one motion. -/
theorem Chart.Lifts.unique {n m : t.iwahoriWeyl v₀} (hn : C.Lifts t n g) (hm : C.Lifts t m g)
    (ht : C.Realizes t) (h₀ : t.Position v₀) : n = m := by
  apply t.positionAction_injective v₀
  apply Equiv.ext
  intro v
  apply Subtype.ext
  apply (hn v.val v.property).target_eq (hm v.val v.property) ht
  simpa only [sub_sub_sub_cancel_right] using
    (ht.iwahoriWeyl_displacement h₀ n.property v.val v.property).sub
      (ht.iwahoriWeyl_displacement h₀ m.property v.val v.property)

end Langlands.Endoscopy.Weighted.Facet
