import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs
import Langlands.Correspondence.Laumon.LocalFourierInfinityInfinityVanishingReduction

/-!
# Restriction of the nearby stalk at `∞'` to the point `(0, ∞')`

In the proof of Laumon 1987, (2.5.5), printed p. 168, the stationary phase (2.3.3.1)(iii),
p. 161, writes the nearby stalk at `∞'` of the transform of `j_!F[1]` as the product of the
stalks of the vanishing cycles at the singular points of `𝔾_m`. This module proves the
following. Suppose the stationary-phase fan is a limit, the image of `(0, ∞')` is a singular
point, every other singular point is the image of `(∞, ∞')`, and the stalk at `(∞, ∞')`
vanishes in degree `-1`. Then the restriction from the nearby stalk to the stalk at `(0, ∞')`
is an isomorphism in degree `-1`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Restriction

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The image of the closed pair `(0, ∞')` in the chart at `∞'`, as a singular point of `𝔾_m`
when it lies outside `𝔾_m × s̄`. -/
def zeroInfinitySingularPoint
    (h : ∀ y, localFourierGlobalStrictPoint k .zeroInfinity y ∉
      infiniteFourierLisseSpecialOpen k (gmOpen k)) :
    infiniteFourierSingularPoints k (gmOpen k) :=
  ⟨localFourierGlobalStrictPoint k .zeroInfinity, localFourierGlobalStrictPoint_zeroInfinity_comp k,
    h⟩

/-- The singular points of `𝔾_m` at `∞'` form a finite set. -/
theorem finite_infiniteFourierSingularPoints_gmOpen :
    Finite (infiniteFourierSingularPoints k (gmOpen k)) :=
  (infiniteFourierSupportGeometry k (gmOpen k) (gmOpen_nonempty_points k)).1

/-- At the image of `(∞, ∞')`, the degree `-1` stalk is the one of the closed pair. -/
theorem isZero_singularPointStalkCohomology_of_eq {ψ : AddChar k (PadicAlgCl ℓ)}
    {K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (j : infiniteFourierSingularPoints k (gmOpen k))
    (h : j.1 = localFourierGlobalStrictPoint k .infinityInfinity)
    (hz : IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (infiniteFourierChartVanishingCycles ℓ ψ K)
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1))) :
    IsZero (infiniteFourierVanishingStalk ℓ ψ K j) := by
  obtain ⟨x, hx, hxU⟩ := j
  dsimp only at h
  subst h
  exact hz

/-- Suppose that every singular point of `𝔾_m` is the image of `(0, ∞')` or of `(∞, ∞')` and
that degree `-1` of the stalk at `(∞, ∞')` vanishes. Then degree `-1` of the stalk vanishes at
every singular point other than the image of `(0, ∞')`. -/
theorem isZero_singularPointStalkCohomology_of_ne
    (hB2 : InfiniteFourierGmSingularPointsStatement.{u}) {ψ : AddChar k (PadicAlgCl ℓ)}
    {K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hz : IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (infiniteFourierChartVanishingCycles ℓ ψ K)
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1)))
    (j : infiniteFourierSingularPoints k (gmOpen k))
    (hj : j ≠ zeroInfinitySingularPoint (hB2 k).1) :
    IsZero (infiniteFourierVanishingStalk ℓ ψ K j) := by
  rcases (hB2 k).2 j with h | h
  · exact absurd (Subtype.ext h) hj
  · exact isZero_singularPointStalkCohomology_of_eq j h hz

/-- Let `K` be a complex whose stationary-phase fan on `𝔾_m` is a limit. Suppose that the image
of `(0, ∞')` is a singular point of `𝔾_m`, that every other singular point is the image of
`(∞, ∞')`, and that degree `-1` of the stalk at `(∞, ∞')` vanishes. Then the projection to the
factor at `(0, ∞')` is an isomorphism in degree `-1`. -/
theorem isIso_homology_infiniteFourierStalkRestriction_zeroInfinity
    (hB2 : InfiniteFourierGmSingularPointsStatement.{u}) {ψ : AddChar k (PadicAlgCl ℓ)}
    {K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hlim : IsLimit (Fan.mk
      (L((finiteFourierTargetPoint k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (infiniteFourierTargetNearbyCycles ℓ ψ K))
      (fun x : infiniteFourierSingularPoints k (gmOpen k) =>
        infiniteFourierStalkRestriction ℓ ψ K x.1 x.2.1)))
    (hz : IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (infiniteFourierChartVanishingCycles ℓ ψ K)
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1))) :
    IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
      (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
        (infiniteFourierStalkRestriction ℓ ψ K (localFourierGlobalStrictPoint k .zeroInfinity)
          (localFourierGlobalStrictPoint_zeroInfinity_comp k)))) := by
  have := additive_pointCohomologyFunctor ℓ (strictResidueRing k) (-1)
  exact Fan.IsLimit.isIso_map_proj_of_isZero (hJ := finite_infiniteFourierSingularPoints_gmOpen)
    hlim (pointCohomologyFunctor ℓ (strictResidueRing k) (-1)) (zeroInfinitySingularPoint (hB2 k).1)
    (isZero_singularPointStalkCohomology_of_ne hB2 hz)

end Restriction

end Langlands.Henniart.Laumon
