import Langlands.Endoscopy.Weighted.OrdinaryPlace

/-! # The completed ambient group and the centralizer in one Laurent expansion -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open Langlands.LocalGalois.Separable Langlands.LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra
attribute [local instance] Langlands.Henniart.Laumon.laurentSeries_valuativeExtension
attribute [local instance] CompletedLoops.seriesTower
open CompletedLoops

variable {K : Type u} [Field K]
  {D G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
local notation "R" => PowerSeries K
local notation "F" => LaurentSeries K

/-- Expansion intertwines a map on the generic fibre and any map of disc models
inducing it. -/
theorem CompletedLoops.branchPoints_map {Ω L : Type u} [Field Ω] [Algebra K Ω]
    [Field L] [Algebra F L] {J H : GroupScheme (Spec (CommRingCat.of F))}
    (i : J ≅ (baseChange (Spec.algebraMap R F)).obj D)
    (u : H ≅ (baseChange (Spec.algebraMap R F)).obj G)
    (f : J ⟶ H) (j : D ⟶ G)
    (hc : intoModel i ≫ j.hom.hom.left = f.hom.hom.left ≫ intoModel u)
    (e : L ≃ₐ[F] LaurentSeries Ω) (x : rationalPoints (baseChanged F L J)) :
    branchPoints K Ω u e (rationalPoints.map ((baseChange (baseMap F L)).map f) x) =
      branchPoints K Ω i e x ≫ j.hom.hom := by
  apply Over.OverMorphism.ext
  change (genericPoints u (LaurentSeries Ω) (rationalTransport H e _)).left =
    (genericPoints i (LaurentSeries Ω) (rationalTransport J e x) ≫ j.hom.hom).left
  rw [transport_map, Over.comp_left, genericPoints_left, genericPoints_left,
    baseChangeCoeffEquiv_map, affinePointsTarget_apply, Over.comp_left, Category.assoc]
  change _ ≫ f.hom.hom.left ≫ intoModel u = (_ ≫ intoModel i) ≫ j.hom.hom.left
  rw [Category.assoc, hc]

namespace OrdinaryPlace
variable [Finite K] (P : OrdinaryPlace (LaurentSeries K))
  (i : P.chart.T.toGrp ≅ (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj D)
  (u : P.C.G ≅ (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G)
  (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

/-- Use the same expansion of the completed field as in `point`. -/
def ambientPoint : P.ambient ≃* (Loop.loop G).obj (CommAlgCat.of K Ω) :=
  branchPoints K Ω u (exists_expansion K Ω i).choose

theorem ambientPoint_embed (j : D ⟶ G)
    (hc : intoModel i ≫ j.hom.hom.left = P.chart.ambient.hom.hom.left ≫ intoModel u)
    (x : P.center) :
    P.ambientPoint i u Ω (P.orbits.orbits.embed x) = P.point i Ω x ≫ j.hom.hom :=
  branchPoints_map i u P.chart.ambient j hc (exists_expansion K Ω i).choose x

theorem ambientPoint_integral (j : G.X.left ⟶ P.C.B.group.X.left) [UniversallyClosed j]
    (hc : intoModel u ≫ j = intoModel P.C.B.genericIso.symm) (x : P.ambient) :
    x ∈ P.subgroup.integral ↔ P.ambientPoint i u Ω x ∈ Loop.integral G (CommAlgCat.of K Ω) := by
  have h := branchPoints_integral K Ω P.C.B u (𝟙 P.C.G) j
    (hc.trans (Category.id_comp _).symm) (exists_expansion K Ω i).choose
    (exists_expansion K Ω i).choose_spec.1 x
  rw [CategoryTheory.Functor.map_id, rationalPoints.map_apply] at h
  change (x ≫ 𝟙 _) ∈ _ ↔ _ at h
  rw [Category.comp_id] at h
  exact h

end OrdinaryPlace
end Langlands.Endoscopy.Weighted
