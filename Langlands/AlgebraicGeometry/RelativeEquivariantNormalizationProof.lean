import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Equalizer
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Lift
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Reduced
import Langlands.AlgebraicGeometry.NormalizationGeometricPointsProof
import Langlands.AlgebraicGeometry.NormalizationModuliProof

/-! # Moduli of simultaneous normalizations for a relative finite étale group -/

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

open RelativeEquivariantNormalization

/-- Equalizing the two ordinary classifying maps constructs the relative
moduli scheme and retains the bijection on geometric points. -/
theorem relativeEquivariantNormalization_of_ordinary (ordinary : NormalizationModuliStatement.{u}) :
    RelativeEquivariantNormalizationStatement.{u} := by
  intro Y X A q x _ W _ _ ρ h
  obtain ⟨B, p, N, hp, hft, hqc, hN⟩ := ordinary Y X A q x h
  obtain ⟨V, q', D, r, C, f, g, h', hC, hr, _, _, hf, hg, criterion, respect⟩ :=
    relativeActionLift ordinary Y X A q x W ρ h B p N hN
  have hB := (normalizationGeometricPoints.{u, u} Y A (q ≫ x)
    (fun _ _ _ a => h.reducedCurveFamily a)).2.1 _ _ N hN
  have hD := (normalizationGeometricPoints.{u, u} V A (q' ≫ x)
    (fun _ _ _ a => h'.reducedCurveFamily a)).2.1 _ _ C hC
  obtain ⟨E, i, hi, he, hl, hE⟩ := closed_equalizer hf hg hB hD
  have locus := IsLiftLocus.of_equalizer he hl criterion
  obtain ⟨P, hP⟩ := locus.exists_universal hN respect
  exact ⟨E, i ≫ p, P, inferInstance, inferInstance, inferInstance, hP, hE⟩

/-- Simultaneous normalizations with a lifted relative finite étale group
action admit a universal family over a scheme bijective on geometric points. -/
theorem relativeEquivariantNormalization : RelativeEquivariantNormalizationStatement.{u} :=
  relativeEquivariantNormalization_of_ordinary normalizationModuli

end Langlands.AlgebraicGeometry
