import Langlands.Geometry.Building.KPMoyPrasadUnitaryLieVector
import Langlands.Geometry.Building.KPMoyPrasadUnitaryLieCenter
import Langlands.Geometry.Building.KPMoyPrasadUnitaryCorrectedFactor

/-! # The value of the central product comparison in a unitary chart -/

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

/-- With the corrected central parameter `p₀`, the Moy–Prasad value is the sum of the
intrinsic vector coordinate of the point and the doubled-root coordinate of the
central factor. -/
theorem moyPrasadLieValue_eq_of_central (hQ : Q.IsMoyPrasadChart) [Smooth H.X.hom]
    [IsAffineHom Q.U.X.hom] [IsAffineHom Q.U₂.X.hom] [IsAffineHom Q.pairing.V.X.hom]
    (θV : rationalPoints H → GenericLie O H) (hV : IsBlockVectorLie B.i a.1.val O θV)
    (p p₀ : rationalParameters Q.coords.base Q.coords.extension) (h₀ : p₀.first = 0)
    (hsec : p₀.second = p.second - Q.coords.normalizedValuation_isRamified.traceOneMax *
      p.first * conjugation Q.coords.base Q.coords.extension p.first) :
    θV (rationalPoints.map Q.coords.inclusion (Q.parameterPoint p)) +
      B.moyPrasadDoubleVectorLie a (rationalPoints.map Q.coords.inclusion (Q.parameterPoint p₀)) =
      Q.moyPrasadLieValue hQ p :=
  (congrArg₂ (· + ·) (Q.map_lieOf_vector_eq hQ θV hV p).symm
    (Q.map_lieOf_central_eq hQ p₀ h₀).symm).trans
    (Q.moyPrasadLieValue_eq_add hQ p p₀ hsec).symm

/-- The chart's tangent coordinates coincide with the two intrinsic Lie vectors of
its factorization by the corrected central parameter. -/
theorem moyPrasadLieValue_eq_sum (hQ : Q.IsMoyPrasadChart)
    (ha : 2 • a.1.val ∈ relativeRoots B.i) (x : B.Apartment) (r : ℝ≥0)
    (θV : rationalPoints H → GenericLie O H) (hV : IsBlockVectorLie B.i a.1.val O θV)
    (p : rationalParameters Q.coords.base Q.coords.extension)
    (hp : rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) ∈
      B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a.1) :
    ∃ v ∈ B.filtration x a.1.val r, ∃ w ∈ B.filtration x (2 • a.1.val) r,
      v * w = rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) ∧
      θV v + B.moyPrasadDoubleVectorLie a w = Q.moyPrasadLieValue hQ p := by
  obtain ⟨p₀, h₀, hsec, hw⟩ := Q.coords.exists_central_mem_filtration hQ.1 ha x r.2 p hp
  let f : rationalParameters Q.coords.base Q.coords.extension →* rationalPoints H :=
    (rationalPoints.map Q.coords.inclusion).comp Q.coords.pointsEquiv.symm.toMonoidHom
  let v := f (p * p₀⁻¹)
  let w := f p₀
  have hv : v ∈ B.filtration x a.1.val r :=
    Q.corrected_factor_mem hQ ha x r p p₀ h₀ hsec hp
  have hw' : w ∈ B.filtration x (2 • a.1.val) r := hw
  have hprod : v * w = f p :=
    (map_mul f _ _).symm.trans (congrArg f (inv_mul_cancel_right p p₀))
  refine ⟨v, hv, w, hw', hprod, ?_⟩
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom Q.U.X.hom := Q.root_isAffineHom x
  let : IsAffineHom Q.U₂.X.hom := IsVectorGroupOfDimension.isAffineHom ⟨Q.e', Q.he'⟩
  let : IsAffineHom Q.pairing.V.X.hom := IsVectorGroupOfDimension.isAffineHom ⟨Q.e, Q.he⟩
  have hvm : v ∈ rootGroupPoints B.i a.1.val := B.filtration_le_rootGroup x _ _ hv
  have hwm : w ∈ rootGroupPoints B.i (2 • a.1.val) := B.filtration_le_rootGroup x _ _ hw'
  have hvp : θV v = θV (f p) :=
    (hV.apply_mul_of_double hvm hwm).symm.trans (congrArg θV hprod)
  exact (congrArg (· + B.moyPrasadDoubleVectorLie a w) hvp).trans
    (Q.moyPrasadLieValue_eq_of_central hQ θV hV p p₀ h₀ hsec)

end Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates
