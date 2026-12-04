import Langlands.Geometry.Building.KPMoyPrasadUnitaryChartLie
import Langlands.Geometry.Building.HeisenbergRootVectorLie

/-! # The central part of the Moy–Prasad value in a unitary chart -/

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

/-- The tangent vector with central chart coordinates of a point of the doubled root group
and no vector part is the intrinsic doubled-root coordinate of the point. -/
theorem map_lieOf_center_eq (hQ : Q.IsMoyPrasadChart) [Smooth H.X.hom]
    [IsAffineHom Q.U.X.hom] [IsAffineHom Q.U₂.X.hom] [IsAffineHom Q.pairing.V.X.hom]
    (w : rationalPoints Q.U₂) :
    GenericLie.map O Q.jU (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O 0
      (Multiplicative.toAdd (rationalVectorCoordinates Q.e' w))) =
      B.moyPrasadDoubleVectorLie a (rationalPoints.map Q.j₂ w) :=
  map_lieOf_center_eq_rootVectorLie (N := Q.normalForm) Q.he Q.he' (Q.chartPairing hQ) hQ.2.2.2
    B.isMaximalSplitTorus.1.1
    (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0))
    (hasNoHigherRoots_two_nsmul (B.rootBlock_noHigherMultiples a)) O w

/-- For a central parameter `p₀ = (0, v₀)`, the central chart tangent `B v₀` is the intrinsic
doubled-root coordinate of the coordinate point of `p₀`. -/
theorem map_lieOf_central_eq (hQ : Q.IsMoyPrasadChart) [Smooth H.X.hom]
    [IsAffineHom Q.U.X.hom] [IsAffineHom Q.U₂.X.hom] [IsAffineHom Q.pairing.V.X.hom]
    (p₀ : rationalParameters Q.coords.base Q.coords.extension) (h₀ : p₀.first = 0) :
    GenericLie.map O Q.jU (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O 0
      (Q.chartData.B p₀.second)) =
      B.moyPrasadDoubleVectorLie a
        (rationalPoints.map Q.coords.inclusion (Q.parameterPoint p₀)) := by
  let e := rationalVectorCoordinates Q.e'
  let w : rationalPoints Q.U₂ := e.symm (Multiplicative.ofAdd (Q.chartData.B p₀.second))
  have hw : rationalPoints.map Q.chartData.ψ (Q.parameterPoint p₀) =
      w ≫ Q.normalForm.inclusion.hom.hom :=
    Q.parameterPoint_of_first_eq_zero hQ.2.1 p₀ h₀
  have hwmap : rationalPoints.map Q.j₂ w =
      rationalPoints.map Q.coords.inclusion (Q.parameterPoint p₀) := by
    calc
      w ≫ Q.j₂.hom.hom = (w ≫ Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom := by
        rw [Category.assoc, Q.normalForm.inclusion_comp_hom]
      _ = rationalPoints.map Q.chartData.ψ (Q.parameterPoint p₀) ≫ Q.jU.hom.hom :=
        congrArg (fun z => z ≫ Q.jU.hom.hom) hw.symm
      _ = rationalPoints.map Q.coords.inclusion (Q.parameterPoint p₀) :=
        Q.map_parameterPoint_comp_jU p₀
  have hwcoord : Multiplicative.toAdd (e w) = Q.chartData.B p₀.second :=
    congrArg Multiplicative.toAdd
      (e.apply_symm_apply (Multiplicative.ofAdd (Q.chartData.B p₀.second)))
  have hW := Q.map_lieOf_center_eq hQ w
  exact (congrArg (fun c => GenericLie.map O Q.jU
      (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O 0 c)) hwcoord).symm.trans
    (hW.trans (congrArg (B.moyPrasadDoubleVectorLie a) hwmap))

end Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates
