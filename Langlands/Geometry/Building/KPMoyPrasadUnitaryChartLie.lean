import Langlands.Geometry.Building.KPMoyPrasadMultipliableProduct
import Langlands.Geometry.Building.KPMoyPrasadUnitaryChart
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # Tangent coordinates of a Moy–Prasad unitary chart -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable
open Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm SU3Root

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {B : MaximalUnramified.BuildingData F H} {a : B.IndivisibleRoot}
  (Q : ValuedUnitaryHeisenbergCoordinates B a.1)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- The representative of the ordinary root group in the chart is affine. -/
theorem root_isAffineHom (x : B.Apartment) : IsAffineHom Q.U.X.hom :=
  isAffineHom_of_over_iso ((Grp.forget _).mapIso (Q.hjU.isoOfIsRepresentedBy Q.coords.isRootSubgroup))
    (Q.coords.blockModel x 0).generic_isAffineHom

/-- The bilinear pairing of the chart coordinates of a Moy–Prasad chart. -/
theorem chartPairing (hQ : Q.IsMoyPrasadChart) :
    IsBilinearVectorPairing Q.e Q.e' Q.normalForm.cocycle :=
  Q.normalForm.isBilinearVectorPairing_cocycle B.isMaximalSplitTorus.1.1
    (mem_relativeRoots.mp a.1.2).1 hQ.2.2.1 hQ.2.2.2

/-- The Moy–Prasad value is the image of a chart tangent vector. -/
theorem moyPrasadLieValue_eq_map (hQ : Q.IsMoyPrasadChart) [IsAffineHom Q.U.X.hom]
    (p : rationalParameters Q.coords.base Q.coords.extension) :
    Q.moyPrasadLieValue hQ p = GenericLie.map O Q.jU
      (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O (Q.chartData.A p.first)
        (Q.chartData.B (p.second - Q.coords.normalizedValuation_isRamified.traceOneMax *
          p.first * conjugation Q.coords.base Q.coords.extension p.first))) :=
  rfl

/-- Splitting the Moy–Prasad value along the corrected central parameter. -/
theorem moyPrasadLieValue_eq_add (hQ : Q.IsMoyPrasadChart) [IsAffineHom Q.U.X.hom]
    (p p₀ : rationalParameters Q.coords.base Q.coords.extension)
    (hsec : p₀.second = p.second - Q.coords.normalizedValuation_isRamified.traceOneMax *
      p.first * conjugation Q.coords.base Q.coords.extension p.first) :
    Q.moyPrasadLieValue hQ p =
      GenericLie.map O Q.jU (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O
        (Q.chartData.A p.first) 0) +
      GenericLie.map O Q.jU (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O 0
        (Q.chartData.B p₀.second)) := by
  rw [Q.moyPrasadLieValue_eq_map hQ p, ← hsec, ← map_add, ← lieOf_add, add_zero, zero_add]

end Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates
