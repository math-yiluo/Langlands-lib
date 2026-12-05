import Langlands.Geometry.Building.KPMoyPrasadProductHom
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadTransport
import Langlands.Geometry.Building.KPMoyPrasadProductGeneration

/-! # Naturality on the weakly induced torus factor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The weakly induced torus comparison is natural on depth representatives. -/
theorem moyPrasadWeaklyInducedTorusHom_commutes
    {T U : CommGroupScheme (Spec (CommRingCat.of K))}
    [IsAffine T.X.left] [IsAffine U.X.left] {hT : IsTorus T.toGrp} {hU : IsTorus U.toGrp}
    {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    (hWeak : IsWeaklyInducedTorus F T) (hWeak' : IsWeaklyInducedTorus F U)
    (f : T ⟶ U) :
    MoyPrasadHom.Commutes (rationalPoints.map (CommGroupScheme.groupHom f))
      (GenericLie.map O (CommGroupScheme.groupHom f)).toAddMonoidHom
      (moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak)
      (moyPrasadWeaklyInducedTorusHom F U hU hr hrs hs hWeak') := by
  intro g g' hg X Y hY hX
  have hg' : g' = minimalCongruentPointsMap F hT hU f r g := Subtype.ext hg
  let eT := minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak
  let eU := minimalCongruentMoyPrasadOfWeaklyInduced F U hU r s hr hrs hs hWeak'
  change eT (QuotientGroup.mk g) = Multiplicative.ofAdd (QuotientAddGroup.mk X) at hX
  change eU (QuotientGroup.mk g') = Multiplicative.ofAdd (QuotientAddGroup.mk Y)
  have h := minimalCongruentMoyPrasadOfWeaklyInduced_natural F T hT r s hr hrs hs hU
    hWeak hWeak' f (QuotientGroup.mk g)
  change eU (QuotientGroup.mk (minimalCongruentPointsMap F hT hU f r g)) =
    Multiplicative.ofAdd (minimalCongruentLieQuotientMap F hT hU f r s
      (Multiplicative.toAdd (eT (QuotientGroup.mk g)))) at h
  rw [hg', h, hX]
  exact congrArg (fun Z : (minimalCongruentLie F U hU r).toAddSubgroup =>
    Multiplicative.ofAdd (QuotientAddGroup.mk Z)) (Subtype.ext hY.symm)

namespace MaximalUnramified.BuildingData

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- On the torus image, the two product comparisons have representatives related by the
differential of the torus-matching automorphism. -/
theorem IsMoyPrasadProductHom.torus_representatives
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    {B B' : BuildingData F H}
    {hT : IsTorus B.centralizer.Z} {hT' : IsTorus B'.centralizer.Z}
    {θ : H ≅ H} (e : B.S ≅ B'.S)
    (he : B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)
    {x : B.Apartment} {x' : B'.Apartment}
    {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT')}
    {φ : B.UnramifiedMoyPrasadHom hT x r s} {φ' : B'.UnramifiedMoyPrasadHom hT' x' r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hφ' : B'.IsMoyPrasadProductHom hT' x' hr hrs hs hWeak' φ')
    (g : B.minimalCongruentMoyPrasad hT x r) (g' : B'.minimalCongruentMoyPrasad hT' x' r)
    (hgg' : (g' : rationalPoints H) = rationalPoints.map θ.hom g)
    (hg : (g : rationalPoints H) ∈ (B.minimalCongruentTorusFiltration hT r).map
      (rationalPoints.map B.centralizer.j)) :
    ∃ (X : (B.moyPrasadDepthLie hT x r).toAddSubgroup)
      (Y : (B'.moyPrasadDepthLie hT' x' r).toAddSubgroup),
      Y.val = GenericLie.map O θ.hom X.val ∧
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
      φ' g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  let c := centralizerComparisonIso B B' e θ he
  let f : B.centralizerTorus hT ⟶ B'.centralizerTorus hT' := Additive.ofMul c.hom
  have hc : c.hom ≫ B'.centralizer.j = B.centralizer.j ≫ θ.hom :=
    centralizerComparisonIso_hom_comp B B' e θ he
  let d := GenericLie.map O c.hom
  let d₁ := GenericLie.map O B.centralizer.j
  let d₂ := GenericLie.map O B'.centralizer.j
  obtain ⟨z, hz, hzg⟩ := Subgroup.mem_map.mp hg
  let z₁ : B.minimalCongruentTorusFiltration hT r := ⟨z, hz⟩
  let z₂ := minimalCongruentPointsMap F hT hT' f r z₁
  have hz₂ : (g' : rationalPoints H) = rationalPoints.map B'.centralizer.j z₂.1 := by
    change (g' : rationalPoints H) =
      rationalPoints.map B'.centralizer.j (rationalPoints.map c.hom z)
    rw [← rationalPoints.map_comp_apply, hc, rationalPoints.map_comp_apply, hzg]
    exact hgg'
  let τ := moyPrasadWeaklyInducedTorusHom F (B.centralizerTorus hT) hT hr hrs hs hWeak
  obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (τ z₁))
  let A' : (minimalCongruentLie F (B'.centralizerTorus hT') hT' r).toAddSubgroup :=
    ⟨d A.val, map_minimalCongruentLie_le F _ hT hT' f r (Submodule.mem_map_of_mem A.2)⟩
  let X : (B.moyPrasadDepthLie hT x r).toAddSubgroup := ⟨d₁ A.val,
    B.minimalCongruentTorusLie_le_moyPrasadDepthLie hT x r ⟨A.val, A.2, rfl⟩⟩
  let Y : (B'.moyPrasadDepthLie hT' x' r).toAddSubgroup := ⟨d₂ A'.val,
    B'.minimalCongruentTorusLie_le_moyPrasadDepthLie hT' x' r ⟨A'.val, A'.2, rfl⟩⟩
  have hA₁ : τ z₁ = Multiplicative.ofAdd (QuotientAddGroup.mk A) := hA.symm
  have hA₂ := moyPrasadWeaklyInducedTorusHom_commutes hWeak hWeak' f z₁ z₂ rfl A A' rfl hA₁
  refine ⟨X, Y, ?_, hφ.1 z₁ g hzg.symm A X rfl hA₁, hφ'.1 z₂ g' hz₂ A' Y rfl hA₂⟩
  change GenericLie.map O B'.centralizer.j (GenericLie.map O c.hom A.val) =
    GenericLie.map O θ.hom (GenericLie.map O B.centralizer.j A.val)
  rw [← GenericLie.map_comp, ← GenericLie.map_comp, hc]

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
