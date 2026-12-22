import Langlands.HarmonicAnalysis.HaarLine.Nonarchimedean
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.WeightedIntegrable

/-! # Arbitrary Haar normalizations for the neutral orbital forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.HarmonicAnalysis.HaarLine.Source

attribute [local instance high] Langlands.Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Langlands.Endoscopy.TwistedSpace.quotientBorelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {θ : G ≅ G} (D : Source θ)
  (p : Regular θ) (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
  (dh : Measure (neutralPoints (D.model p).i)) [dh.IsHaarMeasure]

/-- Use any Haar measure on the group and any on the neutral centralizer.
The supplied source comparison measure determines the new quotient measure. -/
def neutralAt : OrbitMeasure dg (neutralPoints (D.model p).i) := by
  let H := neutralPoints (D.model p).i
  let : LocallyCompactSpace H := (D.neutral p).closed.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let := isMulRightInvariant_of_haar (D.neutral p).dh dh
  exact { closed := (D.neutral p).closed, dh := dh, ν := _,
          compat := (D.neutral p).compat.of_haar_change }

@[simp] theorem neutralAt_dh : (neutralAt D p dg dh).dh = dh := rfl

theorem neutralAt_measure : (neutralAt D p dg dh).ν =
    (haarScalarFactor dg D.dg / haarScalarFactor dh (D.neutral p).dh) • (D.neutral p).ν := rfl

variable [CharZero F] [IsAffineHom G.X.hom]

/-- Every source test is integrable on the neutral quotient for every pair of measures. -/
theorem integrable_neutralAt (f : SchwartzBruhat (rationalPoints G)) :
    Integrable (weightedOrbit (rationalTwist θ) p.val (D.le p) D.ω f) (neutralAt D p dg dh).ν :=
  weightedIntegrable _ _ _ (D.le p)
    (semisimpleOrbitProper G D.reductive θ D.finiteOrder p.val (D.model p).toSemisimpleModel
      (D.le p)) dg (neutralAt D p dg dh) D.ω D.continuous f

/-- The discriminant-normalized source linear form with the specified Haar measures. -/
def normalizedAt : Module.Dual ℂ (SchwartzBruhat (rationalPoints G)) :=
  sqrtDiscriminant θ p.val • integrateForms (neutralAt D p dg dh).ν
    (weightedRestriction (rationalTwist θ) p.val (D.le p) D.ω) (integrable_neutralAt D p dg dh)

/-- Change of normalization as an equality of complex linear forms. -/
theorem normalizedAt_eq : normalizedAt D p dg dh =
    ((haarScalarFactor dg D.dg : ℂ) / haarScalarFactor dh (D.neutral p).dh) •
      D.normalized (D.convergence semisimpleOrbitProper weightedIntegrable) p := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.smul_apply, normalized_apply]
  change sqrtDiscriminant θ p.val *
    orbital (rationalTwist θ) p.val (D.le p) (neutralAt D p dg dh) D.ω f = _
  rw [orbital_haar_change D p (neutralAt D p dg dh), smul_eq_mul, mul_left_comm]
  rfl
/-- Evaluating the normalized quotient-line functional gives the normalized form in the
chosen pair of measures, without a separate convergence or compatibility hypothesis. -/
theorem normalizedLine_apply_at (f : SchwartzBruhat (rationalPoints G)) :
    normalizedLine D p f (quotVec _ _ dg dh) = normalizedAt D p dg dh f :=
  normalizedLine_quotVec_of D p (neutralAt D p dg dh) f

/-- The source test quotient with its analytic convergence proof supplied. -/
abbrev sourceTests := D.tests (D.convergence semisimpleOrbitProper weightedIntegrable)

/-- Discriminant-normalized orbital evaluation on the source test quotient with its Haar
line, landing in the Haar line of the neutral centralizer. -/
def normalizedMes : (sourceTests D).Q ⊗[ℂ] Mes (rationalPoints G) →ₗ[ℂ]
    Mes (neutralPoints (D.model p).i) :=
  (coord _ (D.neutral p).dh).symm.toLinearMap.comp
    (((sourceTests D).eval p).comp (testCoord _ (sourceTests D).Q D.dg).toLinearMap)

/-- The centralizer coordinate of the output is evaluation in the Library's fixed frame. -/
theorem normalizedMes_withMeasure (f : SchwartzBruhat (rationalPoints G))
    (x : Mes (rationalPoints G)) :
    coord _ (D.neutral p).dh (normalizedMes D p ((sourceTests D).classOf f ⊗ₜ x)) =
      (sourceTests D).eval p ((sourceTests D).withMeasure f (toMeasureFrame D.dg x)) := by
  unfold normalizedMes sourceTests
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, tests_withMeasure]
  rfl

/-- The same map computes the integral for all prescribed Haar measures. -/
theorem normalizedMes_tmul (f : SchwartzBruhat (rationalPoints G)) :
    normalizedMes D p ((sourceTests D).classOf f ⊗ₜ vec _ dg) =
      normalizedAt D p dg dh f • vec _ dh := by
  apply (coord _ (D.neutral p).dh).injective
  rw [normalizedMes_withMeasure, map_smul, coord_vec, normalizedAt_eq, LinearMap.smul_apply]
  unfold sourceTests
  rw [tests_withMeasure_vec, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_right_comm,
    div_mul_cancel₀ _ (haarScalarFactor_ne_zero _ dh (D.neutral p).dh)]
  rfl

end Langlands.HarmonicAnalysis.HaarLine.Source
