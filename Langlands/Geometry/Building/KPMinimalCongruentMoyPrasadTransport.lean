import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.Geometry.Building.IntegerValuationBuildingComparison
import Langlands.Geometry.Building.CrossTorusApartment
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.RepresentedSubgroupTransport

/-! # Transport of the minimal congruent Moy–Prasad groups between building data

Let `B` and `B'` be building data over `K = F^ur` for groups `H` and `H'` whose
centralizers are tori, and let `f : H ≅ H'` and `e : S ≅ S'` form a commutative square with
the inclusions of the maximal split tori. The module `IntegerValuationBuildingComparison`
compares the apartments of `B` and `B'` along this square. This module proves that `f`
carries `G(K)ᵐᶜ_{x,r}` onto `G'(K)ᵐᶜ_{x',r}`, where `x'` is the image of `x` under the
apartment comparison. Combined with equivariance, this gives the independence of
`G(K)ᵐᶜ_{x,r}` from the apartment chosen to present a point of the building (KP
Propositions 7.3.17 and 7.6.4 for this choice of torus term).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H H' : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom H.X.hom] [IsAffineHom H'.X.hom]
  (B : BuildingData F H) (B' : BuildingData F H')
  (e : B.S ≅ B'.S) (f : H ≅ H')
  (h : B.i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)

include h in
theorem torusCentralizer_comap_comparison :
    (torusCentralizer B'.i).comap f.hom = torusCentralizer B.i :=
  (torusCentralizer_eq_comap_of_iso_square B.i B'.i (CommGroupScheme.groupIso e) f h).symm

/-- The isomorphism `Z ≅ Z'` of the centralizers induced by `f`. -/
def centralizerComparisonIso : B.centralizer.Z ≅ B'.centralizer.Z :=
  B.centralizer.isRepresentedBy.isoOfComap B'.centralizer.isRepresentedBy f
    (torusCentralizer_comap_comparison B B' e f h)

theorem centralizerComparisonIso_hom_comp :
    (centralizerComparisonIso B B' e f h).hom ≫ B'.centralizer.j = B.centralizer.j ≫ f.hom :=
  B.centralizer.isRepresentedBy.isoOfComap_hom_comp B'.centralizer.isRepresentedBy f
    (torusCentralizer_comap_comparison B B' e f h)

variable (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)

/-- The centralizer isomorphism carries `Z(K)ᵐᶜ_r` onto `Z'(K)ᵐᶜ_r`. -/
theorem map_minimalCongruentTorusFiltration_comparison (r : ℝ≥0) :
    (B.minimalCongruentTorusFiltration hT r).map
        (rationalPoints.map (centralizerComparisonIso B B' e f h).hom) =
      B'.minimalCongruentTorusFiltration hT' r := by
  set q := centralizerComparisonIso B B' e f h
  apply le_antisymm
  · exact minimalCongruentFunctoriality F (B.centralizerTorus hT) (B'.centralizerTorus hT') hT hT'
      (Additive.ofMul q.hom : B.centralizerTorus hT ⟶ B'.centralizerTorus hT') r
  · intro z hz
    have hinv : rationalPoints.map q.inv z ∈ B.minimalCongruentTorusFiltration hT r :=
      minimalCongruentFunctoriality F (B'.centralizerTorus hT') (B.centralizerTorus hT) hT' hT
        (Additive.ofMul q.inv : B'.centralizerTorus hT' ⟶ B.centralizerTorus hT) r
        ⟨z, hz, rfl⟩
    refine ⟨rationalPoints.map q.inv z, hinv, ?_⟩
    change (z ≫ q.inv.hom.hom) ≫ q.hom.hom.hom = z
    simp only [Category.assoc, ← Grp.comp_hom_hom, q.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id]

include e h in
/-- `f` carries `j(Z(K)ᵐᶜ_r)` onto `j'(Z'(K)ᵐᶜ_r)`. -/
theorem map_minimalCongruentTorusImage_comparison (r : ℝ≥0) :
    (B.torusImageWith (B.minimalCongruentTorusFiltration hT) r).map (rationalPoints.map f.hom) =
      B'.torusImageWith (B'.minimalCongruentTorusFiltration hT') r := by
  rw [torusImageWith, torusImageWith,
    ← B.map_minimalCongruentTorusFiltration_comparison B' e f h hT hT' r,
    Subgroup.map_map, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun z => ?_
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  rw [← rationalPoints.map_comp_apply, ← rationalPoints.map_comp_apply,
    centralizerComparisonIso_hom_comp]

/-- `f` carries `U_{a,x,s}` onto `U_{e(a),x',s}`, where `x'` is the comparison image of `x`. -/
theorem map_filtration_comparison (x : B.Apartment) (a : characterLattice B.S) (s : ℝ) :
    (B.filtration x a s).map (rationalPoints.map f.hom) =
      B'.filtration (B.apartmentComparison B' e f h x) (characterLattice.congr e a) s := by
  apply SetLike.ext'
  change rationalPoints.map f.hom '' rootFiltration B.i x.val a s =
    rootFiltration B'.i (RootFunctionFamily.transportEquiv e f x.val)
      (characterLattice.congr e a) s
  exact image_rootFiltration_transport e f h x.val a s

/-- `f` carries the root part `G(K)^♯_{x,r}` onto `G'(K)^♯_{x',r}`. -/
theorem map_sharpFiltration_comparison (x : B.Apartment) (r : ℝ≥0) :
    (B.apartment.sharpFiltration x (fun _ => (r : ℝ))).map (rationalPoints.map f.hom) =
      B'.apartment.sharpFiltration (B.apartmentComparison B' e f h x) (fun _ => (r : ℝ)) := by
  rw [B.apartment.sharpFiltration_eq_iSup, B'.apartment.sharpFiltration_eq_iSup,
    Subgroup.map_iSup]
  apply le_antisymm
  · refine iSup_le fun b => ?_
    refine le_trans (le_of_eq (B.map_filtration_comparison B' e f h x b.1 r)) ?_
    exact le_iSup (fun c : relativeRoots B'.i => B'.apartment.filtration
      (B.apartmentComparison B' e f h x) c.1 (r : ℝ)) (relativeRootsTransportEquiv e f h b)
  · refine iSup_le fun c => ?_
    obtain ⟨b, rfl⟩ := (relativeRootsTransportEquiv e f h).surjective c
    refine le_trans (le_of_eq (B.map_filtration_comparison B' e f h x b.1 r).symm) ?_
    exact le_iSup_of_le b le_rfl

/-- **Transport of the minimal congruent Moy–Prasad groups.** `f` carries `G(K)ᵐᶜ_{x,r}`
onto `G'(K)ᵐᶜ_{x',r}`, where `x'` is the image of `x` under the apartment comparison. -/
theorem map_minimalCongruentMoyPrasad_comparison (x : B.Apartment) (r : ℝ≥0) :
    (B.minimalCongruentMoyPrasad hT x r).map (rationalPoints.map f.hom) =
      B'.minimalCongruentMoyPrasad hT' (B.apartmentComparison B' e f h x) r := by
  rw [minimalCongruentMoyPrasad, minimalCongruentMoyPrasad, moyPrasadWith_eq_sup,
    moyPrasadWith_eq_sup, Subgroup.map_sup,
    B.map_minimalCongruentTorusImage_comparison B' e f h hT hT' r,
    B.map_sharpFiltration_comparison B' e f h x r]

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
