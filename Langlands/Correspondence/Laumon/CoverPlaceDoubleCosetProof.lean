import Langlands.Correspondence.Laumon.CoverPlaceDoubleCoset
import Langlands.Correspondence.Laumon.PointCompletionValuationCenter
import Langlands.Correspondence.Laumon.TorsionCompletionSwanTransport

/-!
# Double cosets of the decomposition group above a closed point

The restriction of each transported valuation to the source function field determines
its unique center over the base point. Conjugacy of valuations over a fixed center gives
completion-compatible representatives and identifies the elements with the same center.
-/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LocalGalois.SepClosed (closureValuation_algEquiv_apply)

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option synthInstance.maxHeartbeats 400000 in
private theorem PlaceCompletionDatum.exists_restrictScalars_eq_iff
    {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
    {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}
    (D : PlaceCompletionDatum C W Q)
    (g : Gal(SeparableClosure C.functionField/C.functionField)) :
    (∃ d : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q),
      AlgEquiv.restrictScalarsHom C.functionField d = g) ↔
    ∀ a, D.sepValuation (g a) ≤ 1 ↔ D.sepValuation a ≤ 1 := by
  constructor
  · rintro ⟨d, rfl⟩ a
    have h := D.ι_φ (D.φ.symm d) a
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    change D.sepValuation (d a) ≤ 1 ↔ D.sepValuation a ≤ 1
    rw [D.valuation_apply, D.valuation_apply, h]
    exact iff_of_eq (congrArg (· ≤ 1) (closureValuation_algEquiv_apply
      (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) (D.φ.symm d) (D.ι a)))
  · intro h
    have hg := (D.mem_stabilizer_iff g).mpr h
    let d : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q) :=
      AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun a ↦
        (IntermediateField.mem_fixedField_iff _ _).mp a.2 g hg
    exact ⟨d, AlgEquiv.ext fun _ ↦ rfl⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The double cosets above a closed point are indexed by the points over it, with
representatives aligned with the supplied completion valuations. -/
theorem coverPlaceDoubleCoset : CoverPlaceDoubleCosetStatement.{u} := by
  classical
  intro k _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen _
  let : Algebra X.left.functionField Y.left.functionField :=
    (f.left.functionFieldMap hgen).hom.toAlgebra
  intro τ hτ x cx cy
  let ιX := algebraMap X.left.functionField (SeparableClosure X.left.functionField)
  let ιY := algebraMap Y.left.functionField (SeparableClosure Y.left.functionField)
  let v := cx.datum.sepValuation
  have hτ' (a : X.left.functionField) :
      τ (ιY (algebraMap X.left.functionField Y.left.functionField a)) = ιX a := hτ a
  have hx : IsClosed {x.1} := (Set.ext_iff.mp X.hom.finitePoints_eq_closedPoints x.1).mp x.2
  have : IsDedekindDomain Γ(X.left, cx.W) :=
    isDedekindDomain_of_isAffineOpen_of_smooth X.hom cx.isAffineOpen
  have hx₀ := primeIdealOf_ne_bot_of_isClosed X.hom cx.isAffineOpen ⟨x.1, cx.mem⟩ hx
  have hrep (y : Y.left.finitePoints) :
      ∃ s : Gal(SeparableClosure X.left.functionField/X.left.functionField),
        f.left y.1 = x.1 → ∀ a, v (s (τ a)) ≤ 1 ↔ (cy y).datum.sepValuation a ≤ 1 := by
    by_cases hy : f.left y.1 = x.1
    · let w := (cy y).datum.sepValuation.comap τ.symm.toRingHom
      have hw : IsValuationCenter x.1 (w.comap ιX) := by
        have hcenter := (cy y).isValuationCenter.image f.left hgen
        rw [hy] at hcenter
        apply hcenter.of_isEquiv
        apply Valuation.isEquiv_iff_val_le_one.mpr
        intro a
        change (cy y).datum.sepValuation (ιY (algebraMap X.left.functionField Y.left.functionField a))
            ≤ 1 ↔ (cy y).datum.sepValuation (τ.symm (ιX a)) ≤ 1
        rw [← hτ' a, RingEquiv.symm_apply_apply]
      obtain ⟨s, hs⟩ := cx.exists_algEquiv_of_valuationCenter hx₀ w hw
      refine ⟨s, fun _ a ↦ ?_⟩
      have h := hs (τ a)
      change v (s (τ a)) ≤ 1 ↔ (cy y).datum.sepValuation (τ.symm (τ a)) ≤ 1 at h
      simpa only [RingEquiv.symm_apply_apply] using h
    · exact ⟨1, fun h ↦ False.elim (hy h)⟩
  choose s hs using hrep
  refine ⟨s, ?_, hs⟩
  intro g
  let w := v.comap
    ((g : SeparableClosure X.left.functionField →+* SeparableClosure X.left.functionField).comp
      τ.toRingHom)
  have hw : IsValuationCenter x.1 ((w.comap ιY).comap (f.left.functionFieldMap hgen).hom) := by
    apply cx.isValuationCenter.of_isEquiv
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro a
    change v (ιX a) ≤ 1 ↔
      v (g (τ (ιY (algebraMap X.left.functionField Y.left.functionField a)))) ≤ 1
    rw [hτ' a, show g (ιX a) = ιX a from g.commutes a]
  obtain ⟨z, ⟨hfz, hz⟩, huniq⟩ := existsUnique_valuationCenter_over f.left hgen (w.comap ιY) hw
  have hzClosed : IsClosed {z} := f.left.isClosed_singleton_of_apply (hfz ▸ hx)
  let y : Y.left.finitePoints :=
    ⟨z, (Set.ext_iff.mp Y.hom.finitePoints_eq_closedPoints z).mpr hzClosed⟩
  have : IsDedekindDomain Γ(Y.left, (cy y).W) :=
    isDedekindDomain_of_isAffineOpen_of_smooth Y.hom (cy y).isAffineOpen
  have hy₀ :=
    primeIdealOf_ne_bot_of_isClosed Y.hom (cy y).isAffineOpen ⟨y.1, (cy y).mem⟩ hzClosed
  obtain ⟨h, hh⟩ := (cy y).exists_algEquiv_of_valuationCenter hy₀ w hz
  let t := s y * galoisTransportHom τ hτ h
  have hcompare (a : SeparableClosure Y.left.functionField) :
      v (g (τ a)) ≤ 1 ↔ v (t (τ a)) ≤ 1 := by
    have ht : t (τ a) = s y (τ (h a)) := by
      change (s y * galoisTransportHom τ hτ h) (τ a) = _
      rw [AlgEquiv.mul_apply, galoisTransportHom_apply, RingEquiv.symm_apply_apply]
    rw [ht]
    exact ((hs y hfz (h a)).trans (hh a)).symm
  have hstable (b : SeparableClosure X.left.functionField) :
      v ((g * t⁻¹) b) ≤ 1 ↔ v b ≤ 1 := by
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    simpa only [RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] using
      hcompare (τ.symm (t.symm b))
  obtain ⟨d, hd⟩ := (cx.datum.exists_restrictScalars_eq_iff (g * t⁻¹)).mpr hstable
  have hdecomp : g = AlgEquiv.restrictScalarsHom X.left.functionField d * s y *
      galoisTransportHom τ hτ h := by
    rw [hd, mul_assoc]
    change g = (g * t⁻¹) * t
    rw [mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨y, ⟨hfz, d, h, hdecomp⟩, ?_⟩
  rintro y' ⟨hy', d', h', hg'⟩
  have hkeep := (cx.datum.exists_restrictScalars_eq_iff
    (AlgEquiv.restrictScalarsHom X.left.functionField d')).mp ⟨d', rfl⟩
  have hcenter' : IsValuationCenter y'.1 (w.comap ιY) := by
    apply (cy y').isValuationCenter.of_isEquiv
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro a
    change (cy y').datum.sepValuation (ιY a) ≤ 1 ↔ v (g (τ (ιY a))) ≤ 1
    rw [hg', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hkeep, galoisTransportHom_apply,
      RingEquiv.symm_apply_apply, show h' (ιY a) = ιY a from h'.commutes a]
    exact (hs y' hy' (ιY a)).symm
  exact Subtype.ext (huniq y'.1 ⟨hy', hcenter'⟩)

end Langlands.Henniart.Laumon
