import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.EndPointCharts

/-!
# Cartesian squares of the affine Fourier charts

The affine line in the source projective line pulls back to the punctured trait
at infinity. The open immersion of the Fourier compactification also comes
from this affine chart of the source projective line.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The finite target chart at the rational origin has parameter `t'`. -/
theorem finiteFourierTargetTrait_origin :
    finiteFourierTargetTrait k k (0 : k) = endTraitToChart k .dualZero := by
  simp [finiteFourierTargetTrait, endTraitToChart, endChartCoordinate]
  rfl

/-- The line coordinate restricts to the uniformizer of the chosen end. -/
theorem endTraitToChart_appTop_lineCoordinate (e : FourierEnd) :
    (endTraitToChart k e).appTop (lineCoordinate k) =
      (Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k e) := by
  rw [endTraitToChart, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    isoSpecPolynomial_inv_appTop_lineCoordinate, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp [endChartCoordinate]

/-- In the trait at infinity, the inverse image of the affine chart of the projective line
is the punctured trait. -/
theorem isPullback_puncturedEndToLine_infinity :
    IsPullback (puncturedEndToLine k .infinity) (puncturedEndToTrait k .infinity)
      (ProjectiveLine.affineChart (Spec (.of k))) (endTraitToProjectiveLine k .infinity) := by
  apply IsOpenImmersion.isPullback
  · have h := puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity k
    rw [puncturedEndToGm, IsOpenImmersion.lift_fac_assoc] at h
    exact h
  · rw [endTraitToProjectiveLine, Scheme.Hom.comp_preimage, infinityChart_eq,
      ProjectiveLine.infinityChart_preimage_opensRange_affineChart]
    change (endTraitToChart k .infinity) ⁻¹ᵁ (affineLine k).basicOpen (lineCoordinate k) = _
    rw [Scheme.preimage_basicOpen_top, endTraitToChart_appTop_lineCoordinate, basicOpen_eq_of_affine]
    apply TopologicalSpace.Opens.ext
    exact (PrimeSpectrum.localization_away_comap_range (endField k)
      (endUniformizer k .infinity)).symm

/-- The affine open immersion of the Fourier compactification is the pullback of the
standard source affine chart. -/
theorem isPullback_fourierProjectionCompactification_source :
    IsPullback (affinePlane.fst k) (fourierProjectionCompactification k).i
      (ProjectiveLine.affineChart (Spec (.of k)))
      (ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierLine k).hom) := by
  let e := fourierPlaneIsoRelativeLine k
  apply (affineTraceChart_isPullback (fourierLine k).hom).of_iso'
    e (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom, Category.comp_id]
    exact (AffineSpace.isPullback_map (n := PUnit.{u + 1}) (fourierLine k).hom).isoPullback_inv_fst
  · simp only [Iso.refl_hom]
    rfl
  · rw [Iso.refl_hom, Category.id_comp, Iso.refl_hom, Category.comp_id]
  · rw [Iso.refl_hom, Category.id_comp, Iso.refl_hom]
    exact (Category.comp_id (ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierLine k).hom)).symm

/-- The two Cartesian squares of the source affine chart used at infinity. -/
def FourierEndChartPullbacksStatement : Prop :=
  ∀ (k : Type u) [Field k],
    IsPullback (puncturedEndToLine k .infinity) (puncturedEndToTrait k .infinity)
      (ProjectiveLine.affineChart (Spec (.of k))) (endTraitToProjectiveLine k .infinity) ∧
    IsPullback (affinePlane.fst k) (fourierProjectionCompactification k).i
      (ProjectiveLine.affineChart (Spec (.of k)))
      (ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierLine k).hom)

/-- The source affine chart pulls back to the punctured trait and to the affine Fourier plane. -/
theorem fourierEndChartPullbacks : FourierEndChartPullbacksStatement.{u} :=
  fun k _ ↦ ⟨isPullback_puncturedEndToLine_infinity k,
    isPullback_fourierProjectionCompactification_source k⟩

end Langlands.Henniart.Laumon
