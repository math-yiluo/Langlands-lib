import Langlands.Ngo.Hitchin.BoundaryDisc

/-! # The closed fibre of a formal coordinate disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PowerSeries
open CommRingCat (ofHom)
open Scheme.IdealSheafData

namespace Langlands.Ngo.Hitchin.FormalDisc

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {k : Type u} [Field k]
local notation "O" => PowerSeries k
local notation "I₂" => Ideal.span {(X : PowerSeries k) ^ 2}
local notation "q" => Spec.map (ofHom (Ideal.Quotient.mk I₂))
local notation "c" => Spec.map (ofHom (constantCoeff (R := k)))

private lemma dichotomy (I : Ideal O) : RingHom.ker constantCoeff ≤ I ∨ I ≤ I₂ := by
  by_cases h : (X : O) ∈ I
  · left
    intro a ha
    exact I.mem_of_dvd (X_dvd_iff.mpr ha) h
  right
  intro a ha
  have hn : ¬ IsUnit a := fun hu => h (by rw [Ideal.eq_top_of_isUnit_mem I ha hu]; trivial)
  have hx : X ∣ a := X_dvd_iff.mpr (by
    by_contra he
    exact hn (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr he)))
  obtain ⟨b, rfl⟩ := hx
  have hb : ¬ IsUnit b := fun hu => h (by
    obtain ⟨b, rfl⟩ := hu
    simpa using I.mul_mem_right b.inv ha)
  have hd : X ∣ b := X_dvd_iff.mpr (by
    by_contra he
    exact hb (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr he)))
  rw [Ideal.mem_span_singleton, sq]
  exact mul_dvd_mul_left _ hd

private lemma cut_nonconstant : ¬ ∃ t, q = t ≫ c := by
  rintro ⟨t, ht⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  rw [← Spec.map_comp] at ht
  have h := congrArg (fun a => a.hom X) (Spec.map_injective ht)
  change Ideal.Quotient.mk I₂ X = φ.hom (constantCoeff X) at h
  rw [constantCoeff_X, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    X_pow_dvd_iff] at h
  simpa using h 1 (by decide)

private lemma centre_factor : ∃ i, IsClosedImmersion i ∧ i ≫ q = c := by
  let r := Ideal.Quotient.lift I₂ (constantCoeff (R := k)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp)
  refine ⟨Spec.map (ofHom r), IsClosedImmersion.spec_of_surjective _ (fun a =>
    ⟨Ideal.Quotient.mk I₂ (C a), constantCoeff_C a⟩), ?_⟩
  rw [← Spec.map_comp]
  rfl

/-- A disc whose second order truncation embeds in the ambient scheme has
scheme-theoretic fibre a reduced point over its centre. -/
theorem centre_cartesian {Y : Scheme.{u}} (b : Spec (.of O) ⟶ Y)
    [IsClosedImmersion (q ≫ b)] : IsPullback c (𝟙 _) b (c ≫ b) := by
  obtain ⟨i, hi, hic⟩ := centre_factor (k := k)
  have hc : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _
    (fun a => ⟨C a, constantCoeff_C a⟩)
  have hj : IsClosedImmersion (c ≫ b) := by rw [← hic, Category.assoc]; infer_instance
  refine isPullback_of_isClosedImmersion _ _ _ _ (by rw [Category.id_comp]) ?_
  rw [← ker_fst_of_isClosedImmersion]
  let f := pullback.fst b (c ≫ b)
  let l := pullback.lift c (𝟙 _) (by rw [Category.id_comp] : c ≫ b = 𝟙 _ ≫ c ≫ b)
  refine le_antisymm ((l.le_ker_comp f).trans (by rw [show l ≫ f = c from pullback.lift_fst _ _ _])) ?_
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion f)
  change (c).ker ≤ f.ker
  rcases dichotomy I with h|h
  · -- Modulo I every power series equals its constant term.
    let r := (Ideal.Quotient.mk I).comp (C (R := k))
    have hr : Spec.map (ofHom r) ≫ c = Spec.map (ofHom (Ideal.Quotient.mk I)) := by
      rw [← Spec.map_comp]
      congr 1
      ext a
      change Ideal.Quotient.mk I (C (constantCoeff a)) = Ideal.Quotient.mk I a
      apply Ideal.Quotient.eq.mpr
      exact h (by rw [RingHom.mem_ker, map_sub, constantCoeff_C, sub_self])
    rw [he, Scheme.Hom.ker_comp_of_isIso, ← hr]
    exact Scheme.Hom.le_ker_comp _ _
  · -- The second truncation would lie in the fibre. Cancel its embedding
    -- into Y to obtain a factorization of q through the reduced origin.
    let r := Ideal.Quotient.factor h
    let a := Spec.map (ofHom r) ≫ e.inv
    have ha : a ≫ f = q := by
      unfold a
      rw [he, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp]
      rfl
    let t := a ≫ pullback.snd b (c ≫ b)
    have ht : q ≫ b = t ≫ c ≫ b := by
      rw [← ha, Category.assoc, show f ≫ b = _ from pullback.condition, ← Category.assoc]
    have ht' : 𝟙 _ = t ≫ i := by
      apply (cancel_mono (q ≫ b)).mp
      rw [Category.id_comp, Category.assoc, ← Category.assoc i, hic, ht]
    exact (cut_nonconstant (k := k) ⟨t, by rw [← hic, ← Category.assoc, ← ht', Category.id_comp]⟩).elim

end Langlands.Ngo.Hitchin.FormalDisc
