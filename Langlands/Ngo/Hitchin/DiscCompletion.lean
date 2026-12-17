import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.AdicCompletion.Completeness
import Langlands.Ngo.Hitchin.Jet
import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
import WeilConjectures.AlgebraicGeometry.Curve.SerreDuality
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # A framed disc computes the completed local ring of a smooth curve -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing PowerSeries
open CommRingCat (ofHom)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.FormalDisc

variable {K Ω : Type u} [Field K] [Field Ω]

private lemma completion_of_linear_term {A : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (f : A →+* PowerSeries Ω) [IsLocalHom f]
    (hc : ∀ c : Ω, ∃ a, f a = C c) (hz : ∃ z, X ^ 2 ∣ f z - X) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* PowerSeries Ω,
      ∀ a, e (algebraMap A _ a) = f a := by
  let := f.toAlgebra
  obtain ⟨z, b, hb⟩ := hz
  have hz : f z = X * (1 + X * b) := by rw [sub_eq_iff_eq_add] at hb; rw [hb]; ring
  have hu : IsUnit (1 + X * b) := isUnit_iff_constantCoeff.mpr (by simp)
  have hmem : z ∈ maximalIdeal A := by
    rw [← maximalIdeal_comap f, Ideal.mem_comap, maximalIdeal_eq_span_X,
      Ideal.mem_span_singleton, hz]
    exact dvd_mul_right _ _
  have hm : Ideal.map f (maximalIdeal A) = maximalIdeal (PowerSeries Ω) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (maximalIdeal_comap f).ge) ?_
    rw [maximalIdeal_eq_span_X, Ideal.span_singleton_le_iff_mem]
    have h := Ideal.mem_map_of_mem f hmem
    rw [hz] at h
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    simpa only [mul_assoc, hv, mul_one] using Ideal.mul_mem_right v _ h
  have hi : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    have hk := IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal (RingHom.ker_isPrime f) hne)
    have he := RingHom.mem_ker.mp (show z ∈ RingHom.ker f from hk.symm ▸ hmem)
    exact (mul_ne_zero X_ne_zero hu.ne_zero) (hz.symm.trans he)
  have : Module.IsTorsionFree A (PowerSeries Ω) := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Module.Flat A (PowerSeries Ω) := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have hr : Function.Bijective (ResidueField.map f) := by
    refine ⟨(ResidueField.map f).injective, fun r => ?_⟩
    obtain ⟨s, rfl⟩ := residue_surjective r
    obtain ⟨a, ha⟩ := hc (constantCoeff s)
    refine ⟨residue A a, ?_⟩
    rw [ResidueField.map_residue, ha, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      maximalIdeal_eq_span_X, Ideal.mem_span_singleton, X_dvd_iff]
    simp
  have : IsAdicComplete (maximalIdeal (PowerSeries Ω)) (PowerSeries Ω) := by
    rw [maximalIdeal_eq_span_X]
    infer_instance
  obtain ⟨e, he⟩ := exists_adicCompletion_ringEquiv_of_flat
    (A := A) (B := PowerSeries Ω) (maximalIdeal A).fg_of_isNoetherianRing hm hr
  let i := (AdicCompletion.ofAlgEquiv (maximalIdeal (PowerSeries Ω))).toRingEquiv
  refine ⟨e.trans i.symm, fun a => ?_⟩
  exact (congrArg i.symm (he a)).trans (i.symm_apply_apply _)

private lemma has_linear_term {Y : Scheme.{u}} (d : Spec (.of (PowerSeries K)) ⟶ Y)
    (hd : IsClosedImmersion (Spec.map (ofHom (Ideal.Quotient.mk
      (Ideal.span {(X : PowerSeries K) ^ 2}))) ≫ d)) :
    ∃ z, X ^ 2 ∣ (Scheme.stalkClosedPointTo d).hom z - X := by
  let I := Ideal.span {(X : PowerSeries K) ^ 2}
  let q := ofHom (Ideal.Quotient.mk I)
  let a := Scheme.stalkClosedPointTo d
  have h : IsClosedImmersion (Spec.map (a ≫ q) ≫ Y.fromSpecStalk _) := by
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hd
  have : IsClosedImmersion (Spec.map (a ≫ q)) := IsClosedImmersion.of_comp _ (Y.fromSpecStalk _)
  obtain ⟨z, hz⟩ := surjective_of_isClosedImmersion_SpecMap (a ≫ q) (q X)
  exact ⟨z, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hz)⟩

private lemma linear_term_extension {Y : Scheme.{u}} (φ : K →+* Ω)
    (d : Spec (.of (PowerSeries K)) ⟶ Y) (hd : ∃ z, X ^ 2 ∣ (Scheme.stalkClosedPointTo d).hom z - X) :
    ∃ z, X ^ 2 ∣ (Scheme.stalkClosedPointTo (Spec.map (ofHom (PowerSeries.map φ)) ≫ d)).hom z - X := by
  let x := d (closedPoint (PowerSeries K))
  let g := Scheme.stalkClosedPointTo d ≫ ofHom (PowerSeries.map φ)
  have h : IsLocalHom g.hom := inferInstanceAs (IsLocalHom
    ((PowerSeries.map φ).comp (Scheme.stalkClosedPointTo d).hom))
  have he : Spec.map (ofHom (PowerSeries.map φ)) ≫ d = Spec.map g ≫ Y.fromSpecStalk x := by
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  obtain ⟨z, hz⟩ := hd
  have hf : X ^ 2 ∣ g.hom z - X := by
    change X ^ 2 ∣ PowerSeries.map φ ((Scheme.stalkClosedPointTo d).hom z) - X
    simpa only [map_pow, map_sub, map_X] using map_dvd (PowerSeries.map φ) hz
  rw [he]
  have hw : (Spec.map g ≫ Y.fromSpecStalk x) (closedPoint (PowerSeries Ω)) = x := by
    rw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  generalize ht : Spec.map g ≫ Y.fromSpecStalk x = t at hw ⊢
  have H (x' : Y) (h' : t (closedPoint (PowerSeries Ω)) = x')
      (a : Y.presheaf.stalk x' ⟶ CommRingCat.of (PowerSeries Ω))
      (ha : Spec.map a ≫ Y.fromSpecStalk x' = t) (b : Y.presheaf.stalk x')
      (hb : X ^ 2 ∣ a.hom b - X) : ∃ c, X ^ 2 ∣ (Scheme.stalkClosedPointTo t).hom c - X := by
    subst x'
    have e : Scheme.stalkClosedPointTo t = a := Spec.map_injective
      ((cancel_mono (Y.fromSpecStalk _)).mp ((Scheme.Spec_stalkClosedPointTo_fromSpecStalk t).trans ha.symm))
    rw [e]
    exact ⟨b, hb⟩
  exact H x hw g ht z hf

/-- A disc over `Ω` mapping to a coordinate disc over a subfield induces the
completion at its centre on any smooth curve over `Ω` through which it factors. -/
theorem completion_of_projected_disc {Y S : Scheme.{u}} (p : S ⟶ Spec (.of Ω))
    [SmoothOfRelativeDimension 1 p] (d : Spec (.of (PowerSeries Ω)) ⟶ S)
    (hover : d ≫ p = Spec.map (ofHom C))
    (t : Spec (.of (PowerSeries K)) ⟶ Y) (ht : IsClosedImmersion (Spec.map (ofHom
      (Ideal.Quotient.mk (Ideal.span {(X : PowerSeries K) ^ 2}))) ≫ t))
    (φ : K →+* Ω) (v : S ⟶ Y) (hv : d ≫ v = Spec.map (ofHom (PowerSeries.map φ)) ≫ t) :
    let x := d (closedPoint (PowerSeries Ω))
    let A := S.presheaf.stalk x
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* PowerSeries Ω,
      ∀ a, e (algebraMap A _ a) = (Scheme.stalkClosedPointTo d).hom a := by
  intro x A
  let j := Spec.map (ofHom constantCoeff) ≫ d
  have hj : j ≫ p = 𝟙 _ := by rw [Category.assoc, hover, ← Spec.map_comp, ← Spec.map_id]; congr 1
  have hx : IsClosed ({x} : Set S) := by
    have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id p j hj
    have he : Set.range j = {x} := by
      have : j (closedPoint Ω) = x := by
        have : IsLocalHom (ofHom (constantCoeff (R := Ω))).hom :=
          ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.mpr h⟩
        rw [Scheme.Hom.comp_apply, Spec_closedPoint]
      rw [← this, Set.range_eq_singleton]
      intro a
      rw [Subsingleton.elim a (closedPoint Ω)]
    rw [← he]
    exact j.isClosedEmbedding.isClosed_range
  obtain ⟨hdom, hdvr⟩ := Scheme.isDiscreteValuationRing_stalk_of_isClosed p hx
  apply completion_of_linear_term
  · obtain ⟨b, hb⟩ := Spec.map_surjective (S.fromSpecStalk x ≫ p)
    have e : b ≫ Scheme.stalkClosedPointTo d = ofHom C := by
      apply Spec.map_injective
      rw [Spec.map_comp, hb, ← Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hover]
    exact fun c => ⟨b c, congrArg (fun g => g.hom c) e⟩
  · have H := linear_term_extension φ t (has_linear_term t ht)
    rw [← hv, Scheme.stalkClosedPointTo_comp] at H
    obtain ⟨z, hz⟩ := H
    exact ⟨v.stalkMap x z, hz⟩

end Langlands.Ngo.Hitchin.FormalDisc
