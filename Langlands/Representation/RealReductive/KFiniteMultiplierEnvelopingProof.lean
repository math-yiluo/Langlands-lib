import Langlands.Representation.RealReductive.KFiniteDensityLeftUnitProof
import Langlands.Representation.RealReductive.KFiniteDistributionIntegralExchange
import Langlands.Representation.RealReductive.KFiniteMultiplierEnvelopingStatement

/-! # Proof of multiplier compatibility with enveloping derivatives -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff

namespace Langlands.RealReductive

universe u v

set_option autoImplicit false

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

private theorem leftConvolution_mul_density (R : RealReductiveGroup 𝔸 G)
    (T : Module.End ℂ R.smoothTestFunctions) {p f : G → ℂ}
    (hp : Continuous (fun k : R.maximalCompact => p k)) (hf : f ∈ R.smoothTestFunctions) :
    R.leftConvolution (T * R.densityOperator p) f =
      R.leftConvolution T (R.leftConvolution (R.densityOperator p) f) := by
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := R.expChartedSpace
  let _ := R.lieGroup ∞
  let I := 𝓘(ℝ, R.lieAlgebra)
  have htest (z : G) : (fun y => f (y⁻¹ * z)) ∈ R.smoothTestFunctions :=
    R.comp_mem_smoothTestFunctions hf ((Homeomorph.inv G).trans (Homeomorph.mulRight z))
      ((contMDiff_inv I ∞).mul contMDiff_const)
  funext z
  have happly : R.testApply (R.densityOperator p) (fun y => f (y⁻¹ * z)) =
      (fun y => R.leftConvolution (R.densityOperator p) f (y⁻¹ * z)) := by
    funext y
    rw [R.testApply_densityOperator hp (htest z)]
    simp only [RealReductiveGroup.leftConvolution, R.distributionPairing_eq_testApply]
    rw [R.testApply_densityOperator hp (htest (y⁻¹ * z))]
    simp only [one_mul, mul_inv_rev, mul_assoc]
  change R.distributionPairing (T * R.densityOperator p) (fun y => f (y⁻¹ * z)) =
    R.distributionPairing T (fun y => R.leftConvolution (R.densityOperator p) f (y⁻¹ * z))
  rw [R.distributionPairing_eq_testApply, R.distributionPairing_eq_testApply,
    R.testApply_mul _ _ (htest z), happly]

/-- The left convolution compatibility extends to enveloping derivatives of compact densities. -/
theorem kFiniteMultiplierEnveloping (R : RealReductiveGroup 𝔸 G) :
    KFiniteMultiplierEnvelopingStatement R := by
  intro M hM h hh U a b ha hb
  obtain ⟨p, hp, hUnit⟩ := kFiniteDensityLeftUnit R h hh
  let e (V : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) : R.kFiniteDistributionAlgebra :=
    ⟨R.envelopingTestAction V * R.densityOperator p,
      NonUnitalAlgebra.subset_adjoin ℂ ⟨RealReductiveGroup.SmoothKAutomorphism.refl (R := R),
        V, p, hp, rfl⟩⟩
  have he : (e 1).val = R.densityOperator p := by
    change R.envelopingTestAction 1 * R.densityOperator p = _
    rw [map_one, one_mul]
  have hfix : e 1 * a = a := by
    apply Subtype.ext
    change (e 1).val * a.val = a.val
    rw [he, ha, hUnit]
  have hfactor : e U * a = b := by
    apply Subtype.ext
    change (R.envelopingTestAction U * R.densityOperator p) * a.val = b.val
    rw [hb, mul_assoc, ha, hUnit]
  have hregularized : R.leftConvolution (R.densityOperator p) (M a) = (M a : G → ℂ) := by
    rw [← he, ← hM a (e 1), hfix]
  rw [← hfactor, hM a (e U)]
  change R.leftConvolution (R.envelopingTestAction U * R.densityOperator p) (M a) = _
  rw [leftConvolution_mul_density R _ hp.1 (M a).property.1, hregularized]

end Langlands.RealReductive
