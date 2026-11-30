import Langlands.Correspondence.Laumon.AffineLineCompactCohomology
import Langlands.Correspondence.Laumon.ArithmeticArtinSchreierVanishing

/-!
# Vanishing of arithmetic compact cohomology for a nontrivial Artin–Schreier line

The bounded constructible vanishing `isZero_arithmeticArtinSchreierCompactCohomology` is
transferred to the projective-line compactification of the affine line and to the ambient
derived category by compactification independence of the compactly supported pushforward.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- A nontrivial Artin–Schreier line has zero arithmetic compact cohomology. -/
theorem artinSchreierLineCompactCohomologyVanishing :
    ArtinSchreierLineCompactCohomologyVanishingStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let a := fourierLineStructure k
  let c : Compactification a.left := affineTraceLineCompactification (Spec (.of k))
  let e := boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
    (f := a) c (compactificationOverField a)
  let h := boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ (f := a) c
  let χ := condensedFourierCharacter k ℓ ψ
  let B := boundedConstructibleArithmeticArtinSchreierLine k ℓ χ
  have hB : IsZero ((boundedConstructibleLowerShriek ℓ a).obj B) :=
    isZero_arithmeticArtinSchreierCompactCohomology k ℓ ψ hψ
  have hc : IsZero ((rightDerivedLowerShriekOfCompactification Λ c).obj B.obj) :=
    (((boundedConstructible _).ι.map_isZero (hB.of_iso (e.app B)))).of_iso (h.app B).symm
  exact hc.of_iso ((rightDerivedLowerShriekOfCompactification Λ c).mapIso
    ((DerivedCategory.singleFunctor _ 0).mapIso (artinSchreierCoordIso Λ k χ)))

end Langlands.Henniart.Laumon
