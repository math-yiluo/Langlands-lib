import Langlands.Stabilization.Geometric.UntwistedLevelConjugacy
import Langlands.GroupScheme.Adjoint.BaseChangeProof
import Langlands.GroupScheme.Rational.InfiniteFieldCenterComparisonProof
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # Descent of the untwisted level conjugator -/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Stabilization

open Descent.StableCorrespondence Descent.GeometricCoefficients

section
variable (k L : Type) [Field k] [Field L] [Algebra k L] [IsGalois k L] [Infinite L]
  {G A : GroupScheme (Spec (CommRingCat.of k))} {p : G ⟶ A}

/-- The central discrepancy vanishes in the adjoint quotient, so the image descends. -/
private theorem descendImage (hp : IsAdjointQuotient p)
    (g : rationalPoints (baseChanged k L G))
    (hc : ∀ σ : L ≃ₐ[k] L, g * (rationalConjugate k L G σ g)⁻¹ ∈
      Subgroup.center (rationalPoints (baseChanged k L G))) :
    ∃ m : rationalPoints A, A.constantPoint m (Over.mk (baseMap k L)) =
      baseChangeCoeffEquiv k L G g ≫ p.hom.hom := by
  let q := (GroupScheme.baseChange (baseMap k L)).map p
  have hq : IsAdjointQuotient q := adjointQuotientBaseChangeStatement k L G A p hp
  have hZ : schemeCenterPoints (baseChanged k L G) =
      Subgroup.center (rationalPoints (baseChanged k L G)) :=
    infiniteFieldCenterComparison L _ hq.isConnectedReductive
  let := hp.isAdjoint.isSemisimple.isConnectedReductive.isAffineHom
  let : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have fixed : baseChangeCoeffEquiv k L A (rationalPoints.map q g) ∈
      GaloisPoint.fixedSubgroup k L A := by
    intro σ
    have h : rationalPoints.map q (g * (rationalConjugate k L G σ g)⁻¹) = 1 :=
      (hq.mem_center_iff_comp_eq_one _ _).mp
        (show _ ∈ schemeCenterPoints (baseChanged k L G) from hZ.symm ▸ hc σ)
    rw [map_mul, map_inv, mul_inv_eq_one] at h
    conv_rhs => rw [h]
    rw [baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_map,
      baseChangeCoeffEquiv_rationalConjugate]
    exact DFunLike.congr_fun (G.affinePointsTarget_naturality p
      (CommAlgCat.ofHom σ.toAlgHom)) (baseChangeCoeffEquiv k L G g)
  obtain ⟨y, hy⟩ := (GaloisPoint.mem_range_extend_iff_algebraic k L A _).mpr fixed
  let m := (rationalCoeffEquiv k A).symm y
  have hm : baseChangeCoeffEquiv k L A (baseChangeBasePoint (baseMap k L) A m) =
      baseChangeCoeffEquiv k L A (rationalPoints.map q g) := by
    rw [← rationalExtend_eq_baseChangeBasePoint, baseChangeCoeffEquiv_rationalExtend,
      show rationalCoeffEquiv k A m = y from MulEquiv.apply_symm_apply _ _, hy]
  rw [baseChangeCoeffEquiv_map] at hm
  exact ⟨m, (MulEquiv.apply_symm_apply (baseChangeCoeffEquiv k L A) _).symm.trans hm⟩

omit [IsGalois k L] [Infinite L] in
private theorem act_inverse (hp : IsAdjointQuotient p)
    (g : rationalPoints (baseChanged k L G)) (m : rationalPoints A)
    (hm : A.constantPoint m (Over.mk (baseMap k L)) =
      baseChangeCoeffEquiv k L G g ≫ p.hom.hom) (x : rationalPoints G) :
    baseChangeBasePoint (baseMap k L) G (hp.innerAction.act m⁻¹ x) =
      g⁻¹ * baseChangeBasePoint (baseMap k L) G x * g := by
  let e := baseChangeCoeffEquiv k L G
  have he (y : rationalPoints G) : e (baseChangeBasePoint (baseMap k L) G y) =
      G.constantPoint y (Over.mk (baseMap k L)) := e.apply_symm_apply _
  apply e.injective
  rw [map_mul, map_mul, map_inv, he, he]
  rw [show G.constantPoint (hp.innerAction.act m⁻¹ x) _ =
        hp.innerAction.act (A.constantPoint m⁻¹ (Over.mk (baseMap k L)))
          (G.constantPoint x (Over.mk (baseMap k L))) from
        hp.innerAction.naturality _ _ _,
      constantPoint_inv, hm]
  let a : Over.mk (baseMap k L) ⟶ G.X := e g
  let b := G.constantPoint x (Over.mk (baseMap k L))
  change hp.innerAction.act (a ≫ p.hom.hom)⁻¹ b = a⁻¹ * b * a
  rw [← GrpObj.inv_comp a p.hom.hom, hp.innerAction_act_lift, inv_inv]

omit [IsGalois k L] [Infinite L] in
private theorem extend_inj (hG : IsConnectedReductive G) :
    Function.Injective (baseChangeBasePoint (baseMap k L) G) := by
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro x y h
  rw [← rationalExtend_eq_baseChangeBasePoint, ← rationalExtend_eq_baseChangeBasePoint] at h
  have hh := congrArg (baseChangeCoeffEquiv k L G) h
  rw [baseChangeCoeffEquiv_rationalExtend, baseChangeCoeffEquiv_rationalExtend] at hh
  exact (rationalCoeffEquiv k G).injective (GaloisPoint.extend_injective k L G hh)

end

/-- For the identity twist the inverse of the descended image carries the first set
onto the second under the rational inner action. -/
theorem untwistedLevelConjugacy : UntwistedLevelConjugacyStatement := by
  intro k _ _ B hB A p hp U U' h
  obtain ⟨g, hc, hU⟩ := h
  obtain ⟨m, hm⟩ := descendImage k (AlgebraicClosure k) hp g hc
  refine ⟨m⁻¹, ?_⟩
  apply Set.image_injective.mpr (extend_inj k (AlgebraicClosure k) hp.isConnectedReductive)
  refine Eq.trans ?_ hU
  rw [Set.image_image, Set.image_image]
  apply Set.image_congr
  intro x _
  rw [hB, Functor.mapIso_refl]
  refine (act_inverse k (AlgebraicClosure k) hp g m hm x).trans ?_
  change _ = _ * (g ≫ 𝟙 _)
  rw [Category.comp_id]
  rfl

end Langlands.Stabilization
