import Langlands.Geometry.Building.KPMoyPrasadUnitaryChartLie
import Langlands.Geometry.Building.HeisenbergRootVectorLie

/-! # The vector part of the Moy–Prasad value in a unitary chart -/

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

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} {N : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e' : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
    (hb : IsBilinearVectorPairing e e' N.cocycle)

/-- The vector chart coordinates of the rational chart point `incl(w) · sec(x)` are `x`. -/
theorem ratVec_chartPoint (x : Fin d → k) (w : Fin m → k) :
    ratVec he he' hb (N.chartPoint e e' x w) = x := by
  funext l
  have h : N.chartPoint e e' x w = N.chartEquiv he he' hb (Over.mk (𝟙 _))
      ⟨fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).inv (x i),
        fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).inv (w i)⟩ := by
    rw [chartEquiv_apply, chartPoint_eq_testChartPoint]
  simp only [ratVec, h, MulEquiv.symm_apply_apply]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of k)) (x l)

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

namespace Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {B : MaximalUnramified.BuildingData F H} {a : B.IndivisibleRoot}
  (Q : ValuedUnitaryHeisenbergCoordinates B a.1)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- The tangent vector with the vector chart coordinates of a point of the ordinary root
group and no central part is the intrinsic vector coordinate of the point. -/
theorem map_lieOf_ratVec_eq (hQ : Q.IsMoyPrasadChart) [Smooth H.X.hom]
    [IsAffineHom Q.U.X.hom] [IsAffineHom Q.U₂.X.hom] [IsAffineHom Q.pairing.V.X.hom]
    (θV : rationalPoints H → GenericLie O H) (hV : IsBlockVectorLie B.i a.1.val O θV)
    (g : rationalPoints Q.U) :
    GenericLie.map O Q.jU (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O
      (ratVec Q.he Q.he' (Q.chartPairing hQ) g) 0) = θV (rationalPoints.map Q.jU g) :=
  map_lieOf_ratVec_eq_of_isBlockVectorLie (N := Q.normalForm) Q.he Q.he' (Q.chartPairing hQ)
    hQ.2.2.1 hQ.2.2.2 B.isMaximalSplitTorus.1.1 a.1.property.1
    (B.rootBlock_noHigherMultiples a) O θV hV g

/-- The vector chart coordinates of the chart image of `(u, v)` are `A u`. -/
theorem ratVec_parameterPoint (hQ : Q.IsMoyPrasadChart)
    (p : rationalParameters Q.coords.base Q.coords.extension) :
    ratVec Q.he Q.he' (Q.chartPairing hQ)
      (rationalPoints.map Q.chartData.ψ (Q.parameterPoint p)) = Q.chartData.A p.first := by
  rw [show rationalPoints.map Q.chartData.ψ (Q.parameterPoint p) =
    Q.normalForm.chartPoint Q.e Q.e' (Q.chartData.A p.first)
      (Q.chartData.B p.second + Q.chartData.H p.first p.first) from hQ.2.1 p]
  exact ratVec_chartPoint Q.he Q.he' (Q.chartPairing hQ) _ _

/-- The vector part `A u` of the chart tangent of `p = (u, v)` is the intrinsic vector
coordinate of the coordinate point of `p`. -/
theorem map_lieOf_vector_eq (hQ : Q.IsMoyPrasadChart) [Smooth H.X.hom]
    [IsAffineHom Q.U.X.hom] [IsAffineHom Q.U₂.X.hom] [IsAffineHom Q.pairing.V.X.hom]
    (θV : rationalPoints H → GenericLie O H) (hV : IsBlockVectorLie B.i a.1.val O θV)
    (p : rationalParameters Q.coords.base Q.coords.extension) :
    GenericLie.map O Q.jU (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O
      (Q.chartData.A p.first) 0) =
      θV (rationalPoints.map Q.coords.inclusion (Q.parameterPoint p)) := by
  let g := rationalPoints.map Q.chartData.ψ (Q.parameterPoint p)
  have hY : GenericLie.map O Q.jU (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O
      (ratVec Q.he Q.he' (Q.chartPairing hQ) g) 0) = θV (rationalPoints.map Q.jU g) :=
    Q.map_lieOf_ratVec_eq hQ θV hV g
  have hv : ratVec Q.he Q.he' (Q.chartPairing hQ) g = Q.chartData.A p.first :=
    Q.ratVec_parameterPoint hQ p
  have hz : rationalPoints.map Q.jU g =
      rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) :=
    Q.map_parameterPoint_comp_jU p
  exact (congrArg (fun v => GenericLie.map O Q.jU
      (Q.normalForm.lieOf Q.he Q.he' (Q.chartPairing hQ) O v 0)) hv).symm.trans
    (hY.trans (congrArg θV hz))

end Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates
