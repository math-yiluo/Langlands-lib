import Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension
import Langlands.Geometry.Building.SplitPartBuildingData
import Langlands.FieldTheory.FiniteGaloisCompositeTower
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof

/-! # Scalar extension of the building of a quasi-split group to every finite separable
extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) {B : IntegerValuationBuildingData v G}
  (Z : TorusCentralizerTorusData B.i)

/-- A finite Galois extension of `k` containing `ℓ` and splitting the centralizer torus. -/
structure SplittingTower (ℓ : Type u) [Field ℓ] [Algebra k ℓ] where
  /-- The finite Galois extension. -/
  K : Type u
  [field : Field K]
  [algebra : Algebra k K]
  [algebraTop : Algebra ℓ K]
  [tower : IsScalarTower k ℓ K]
  [finite : FiniteDimensional k K]
  [galois : IsGalois k K]
  /-- It splits the centralizer torus. -/
  split : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj Z.torus).toGrp

/-- Every finite separable extension lies in a finite Galois extension splitting the
centralizer torus. -/
theorem nonempty_splittingTower (ℓ : Type u) [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ]
    [Algebra.IsSeparable k ℓ] : Nonempty (SplittingTower Z ℓ) := by
  obtain ⟨K₀, _, _, _, _, hsplit⟩ := torusFiniteGaloisSplitting k Z.torus.toGrp Z.isTorus
  obtain ⟨K, _, _, _, _, _, _, _, _⟩ :=
    Langlands.FieldTheory.exists_finiteGalois_containing k ℓ K₀
  exact ⟨{ K := K, split := IsSplitTorus.baseChange_fieldTower k K₀ K Z.torus.toGrp hsplit }⟩

include hv hH in
/-- The scalar extension of the building of a quasi-split group to each finite separable
extension, through a chosen finite Galois extension splitting the centralizer torus and
chosen building data on the split part of that torus. -/
def quasiSplitScalarExtensions (hG : IsQuasiSplit G) : FiniteSeparableBuildingExtensions B :=
  fun ℓ _ _ _ _ =>
    letI : Smooth G.X.hom := B.isConnectedReductive.smooth
    letI : LocallyOfFiniteType G.X.hom := inferInstance
    let τ := Classical.choice (nonempty_splittingTower Z ℓ)
    letI := τ.field
    letI := τ.algebra
    letI := τ.algebraTop
    letI := τ.tower
    letI := τ.finite
    letI := τ.galois
    letI : FiniteDimensional ℓ τ.K := FiniteDimensional.right k ℓ τ.K
    letI : IsGalois ℓ τ.K := IsGalois.tower_top_of_isGalois k ℓ τ.K
    let P := Z.galoisCompatiblePinningData (K := τ.K) B.isMaximalSplitTorus.isSplitSubtorus.1
      B.isConnectedReductive rootDatumExistence τ.split
    have hrep : (torusCentralizer (torusCentralizerFactor B.i Z.represents ≫ Z.inclusion)).IsRepresentedBy
        Z.inclusion := by
      rw [torusCentralizerFactor_comp]
      exact Z.represents
    let C := Classical.choice (nonempty_splitPartBuildingData (ℓ := ℓ) hv hH Z.inclusion hG
      B.isMaximalSplitTorus.isSplitSubtorus.1 (torusCentralizerFactor B.i Z.represents)
      Z.isClosedSubgroup hrep)
    quasiSplitFiniteSeparableExtension hv hH P B Z.represents Z.isClosedSubgroup C.building
      C.splitPart C.isLargest C.comp_eq

end Langlands.Geometry.Building
