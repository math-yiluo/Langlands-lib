import Langlands.HarmonicAnalysis.HaarLine.Orbital
import Langlands.Endoscopy.SimultaneousTransfer.Source

/-!
# The line of Haar measures over a nonarchimedean local field

For a group scheme `G` over a nonarchimedean local field `F`, the group `G(F)` of rational
points with its point topology is a second countable locally compact group. This module
specializes the line `Mes (G(F))`, the change laws of orbital integrals and the line-valued
orbital functional to the source data `Source θ` of the simultaneous transfer, and identifies
the fixed `measureFrame` of its tests with the coordinate of its Haar measure.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.HarmonicAnalysis.HaarLine

attribute [local instance high] Langlands.Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Langlands.Endoscopy.TwistedSpace.quotientBorelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- `Mes (G(F))` is one-dimensional. -/
theorem finrank_mes_rationalPoints : Module.finrank ℂ (Mes (rationalPoints G)) = 1 :=
  finrank_mes _

/-- A closed subgroup of `G(F)` is locally compact. -/
theorem locallyCompactSpace_of_isClosed {H : Subgroup (rationalPoints G)}
    (hH : IsClosed (H : Set (rationalPoints G))) : LocallyCompactSpace H :=
  hH.isClosedEmbedding_subtypeVal.locallyCompactSpace

namespace Source

variable {θ : G ≅ G} (D : Source θ)

/-- The neutral subgroup at a regular point, being closed, is locally compact. -/
instance locallyCompactSpace_neutral (p : Regular θ) :
    LocallyCompactSpace (neutralPoints (D.model p).i) :=
  locallyCompactSpace_of_isClosed (D.neutral p).closed

/-- The normalized orbital form is the square root of the discriminant times the orbital
integral for the neutral orbit measure. -/
theorem normalized_apply [IsAffineHom G.X.hom] (h : D.Converges) (p : Regular θ)
    (f : SchwartzBruhat (rationalPoints G)) :
    D.normalized h p f =
      sqrtDiscriminant θ p.val * orbital (rationalTwist θ) p.val (D.le p) (D.neutral p) D.ω f :=
  rfl

/-- **Change of Haar measures in the source orbital integrals.** For another Haar measure
`dg'` on `G(F)` and an orbit measure `m'` for `dg'` on the neutral subgroup at `p`, the
orbital integral for `m'` is `c(dg', D.dg) / c(m'.dh, (D.neutral p).dh)` times the one for
the neutral orbit measure of `D`. -/
theorem orbital_haar_change (p : Regular θ) {dg' : Measure (rationalPoints G)}
    [dg'.IsHaarMeasure] (m' : OrbitMeasure dg' (neutralPoints (D.model p).i))
    (f : rationalPoints G → ℂ) :
    orbital (rationalTwist θ) p.val (D.le p) m' D.ω f =
      ((haarScalarFactor dg' D.dg : ℂ) / haarScalarFactor m'.dh (D.neutral p).dh) *
        orbital (rationalTwist θ) p.val (D.le p) (D.neutral p) D.ω f :=
  HaarLine.orbital_haar_change _ _ (D.le p) (D.neutral p) m' D.ω f

/-- **The normalized orbital form as a functional on the quotient line**
`Mes (G(F)) ⊗ Mes(G_p(F))^*`, for the neutral subgroup `G_p(F)` at `p`. -/
def normalizedLine (p : Regular θ) (f : rationalPoints G → ℂ) :
    Module.Dual ℂ (QuotLine (rationalPoints G) (neutralPoints (D.model p).i)) :=
  sqrtDiscriminant θ p.val • orbitalLine (rationalTwist θ) p.val (D.le p) (D.neutral p) D.ω f

/-- At the quotient vector of the measures of `D`, the line-valued form is the normalized
orbital form of `D`. -/
theorem normalizedLine_quotVec [IsAffineHom G.X.hom] (h : D.Converges) (p : Regular θ)
    (f : SchwartzBruhat (rationalPoints G)) :
    normalizedLine D p f (quotVec _ _ D.dg (D.neutral p).dh) = D.normalized h p f := by
  rw [normalizedLine, LinearMap.smul_apply, orbitalLine_quotVec, normalized_apply, smul_eq_mul]

/-- **Independence of the normalized form.** Read in any other Haar measure `dg'` and orbit
measure `m'`, the line-valued normalized form is the same; at the quotient vector of
`(dg', m'.dh)` it is the normalized orbital integral for `m'`. -/
theorem normalizedLine_eq (p : Regular θ) {dg' : Measure (rationalPoints G)}
    [dg'.IsHaarMeasure] (m' : OrbitMeasure dg' (neutralPoints (D.model p).i))
    (f : rationalPoints G → ℂ) :
    sqrtDiscriminant θ p.val • orbitalLine (rationalTwist θ) p.val (D.le p) m' D.ω f =
      normalizedLine D p f := by
  rw [normalizedLine, orbitalLine_eq _ _ (D.le p) (D.neutral p) m' D.ω f]

theorem normalizedLine_quotVec_of (p : Regular θ) {dg' : Measure (rationalPoints G)}
    [dg'.IsHaarMeasure] (m' : OrbitMeasure dg' (neutralPoints (D.model p).i))
    (f : rationalPoints G → ℂ) :
    normalizedLine D p f (quotVec _ _ dg' m'.dh) =
      sqrtDiscriminant θ p.val * orbital (rationalTwist θ) p.val (D.le p) m' D.ω f := by
  rw [← normalizedLine_eq D p m' f, LinearMap.smul_apply, orbitalLine_quotVec, smul_eq_mul]

/-- **The source tests in the line.** The tests of `D` use the fixed `measureFrame`, in which
`D.dg` has coordinate one. Through `toMeasureFrame D.dg`, `withMeasure` is the test coordinate
of `D.dg` on `Q ⊗ Mes (G(F))`. -/
theorem tests_withMeasure [IsAffineHom G.X.hom] (h : D.Converges)
    (f : SchwartzBruhat (rationalPoints G)) (x : Mes (rationalPoints G)) :
    (D.tests h).withMeasure f (toMeasureFrame D.dg x) =
      testCoord _ (D.tests h).Q D.dg ((D.tests h).classOf f ⊗ₜ x) := by
  rw [testCoord_tmul]
  rfl

/-- In the frame of `D`, the test `f` with a Haar measure `μ'` is `c(μ', D.dg)` times its
class. -/
theorem tests_withMeasure_vec [IsAffineHom G.X.hom] (h : D.Converges)
    (f : SchwartzBruhat (rationalPoints G)) (μ' : Measure (rationalPoints G))
    [μ'.IsHaarMeasure] :
    (D.tests h).withMeasure f (toMeasureFrame D.dg (vec _ μ')) =
      (haarScalarFactor μ' D.dg : ℂ) • (D.tests h).classOf f := by
  rw [tests_withMeasure, testCoord_tmul, coord_vec]

end Source

end Langlands.HarmonicAnalysis.HaarLine
