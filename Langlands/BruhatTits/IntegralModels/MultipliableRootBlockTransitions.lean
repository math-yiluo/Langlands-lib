import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels

/-! # Transitions between block models of a multipliable root

For valued unitary coordinates `P` of a relative root `a` and a point `y` of the apartment, the
block model `P.blockModel y r` is the restricted unitary lattice model `R_{O_E/O} X_{r',s'}`
at the depths `r' = latticeDepth y r` and `s' = 2 latticeDepth y (r/2)`. These depths are
monotone in `r`, so for `r ≤ s` the lattice transition `canonicalWeilLatticeTransition` gives
a homomorphism from the block model at `s` to the block model at `r` extending the identity,
and its special-fibre kernel is smooth, connected and unipotent
(`canonicalWeilLatticeModel_kernel_properties`, the Library's form of KP Lemma C.4.4 combined
with Weil restriction). This module records these facts in terms of `blockModel`.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates

open SU3Root BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  {B : MaximalUnramified.BuildingData F G} {a : relativeRoots B.i}
  (P : ValuedUnitaryRootGroupCoordinates B a)

/-- The block model is smooth. -/
theorem blockModel_isSmooth (y : B.Apartment) (r : ℝ) : (P.blockModel y r).IsSmooth :=
  P.normalizedValuation_isRamified.canonicalWeilLatticeModel_isSmooth
    (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
    P.extension P.normalizedValuation_isValuationIntegers (P.latticeDepth y r)
    (2 * P.latticeDepth y (r / 2))

/-- Both lattice depths of the block model are monotone in the depth `r`. -/
theorem blockModel_depths_le (y : B.Apartment) {r s : ℝ} (hrs : r ≤ s) :
    P.latticeDepth y r ≤ P.latticeDepth y s ∧
      2 * P.latticeDepth y (r / 2) ≤ 2 * P.latticeDepth y (s / 2) := by
  refine ⟨P.latticeDepth_mono y hrs, ?_⟩
  have := P.latticeDepth_mono y (show r / 2 ≤ s / 2 by linarith)
  linarith

/-- **Transitions between block models.** For `r ≤ s` there is a homomorphism from the block
model at `s` to the block model at `r` extending the identity whose special-fibre kernel is
smooth, connected and unipotent. -/
theorem exists_blockModel_transition (y : B.Apartment) {r s : ℝ} (hrs : r ≤ s) :
    ∃ ψ : (P.blockModel y s).Hom (P.blockModel y r) (𝟙 _),
      Smooth (kernel ψ.specialFibreMap).X.hom ∧
        ConnectedSpace (kernel ψ.specialFibreMap).X.left ∧
          IsUnipotent (kernel ψ.specialFibreMap) :=
  ⟨P.normalizedValuation_isRamified.canonicalWeilLatticeTransition
      (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
      P.extension P.normalizedValuation_isValuationIntegers (P.blockModel_depths_le y hrs).1
      (P.blockModel_depths_le y hrs).2,
    P.normalizedValuation_isRamified.canonicalWeilLatticeModel_kernel_properties
      (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
      P.extension P.normalizedValuation_isValuationIntegers (P.blockModel_depths_le y hrs).1
      (P.blockModel_depths_le y hrs).2 _⟩

end Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates
