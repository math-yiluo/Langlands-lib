import Langlands.Endoscopy.Weighted.LiePinnedWeights
import Langlands.Endoscopy.Weighted.LiePinnedIntegral

/-! # Integral points in the pinned ambient torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open EquivariantCharacterValueDescent LieTorusTwist LieLatticePoints Multiplicative LieIntegralChart
open GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel

variable {F K : Type} [Field F] [Field K] [Algebra F K] (N : DiagramPinned F K)

namespace DiagramPinned

/-- The subgroup of the rational pinned torus image integral in the specified model. -/
def integralPoints [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (H : LocalFieldIntegralModel F N.group) : Subgroup (rationalPoints N.group) :=
  H.integralPoints ⊓ (rationalPoints.map N.pin.inclusion).range

private theorem include_extend (x : rationalPoints N.pin.torus.toGrp) :
    N.includePoint ((Lie.affineBaseChangeEquiv F K N.pin.torus.toGrp K).symm
      (GaloisPoint.extend F K N.pin.torus.toGrp (rationalCoeffEquiv F N.pin.torus.toGrp x))) =
      GaloisPoint.extend F K N.group
        (rationalCoeffEquiv F N.group (rationalPoints.map N.pin.inclusion x)) := by
  rw [rationalCoeffEquiv_map]
  refine (Lie.affineBaseChangeEquiv_target F K N.pin.inclusion _).trans ?_
  rw [MulEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality _ N.pin.inclusion
    (CommAlgCat.ofHom (Algebra.ofId F K))) (rationalCoeffEquiv F N.pin.torus.toGrp x)).symm

theorem mem_range_includePoint [IsGalois F K] [IsAffine N.group.X.left]
    (x : rationalPoints N.group) :
    GaloisPoint.extend F K N.group (rationalCoeffEquiv F N.group x) ∈ N.includePoint.range ↔
      x ∈ (rationalPoints.map N.pin.inclusion).range := by
  constructor
  · rintro ⟨t, ht⟩
    have : IsAffine N.pin.torus.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _
      ⟨K, inferInstance, inferInstance, N.pin.isSplitTorus⟩
    have hfix : Lie.affineBaseChangeEquiv F K N.pin.torus.toGrp K t ∈
        GaloisPoint.fixedSubgroup F K N.pin.torus.toGrp := by
      intro τ
      have h : inverseConjugate F K N.pin.torus τ⁻¹ t = t := by
        apply N.includePoint_injective
        rw [N.includePoint_inverseConjugate, ht]
        exact GaloisPoint.conjugate_extend F K N.group τ _
      have e := affineBaseChangeEquiv_inverseConjugate F K N.pin.torus τ.symm t
      rw [AlgEquiv.symm_symm] at e
      exact e.symm.trans (congrArg (Lie.affineBaseChangeEquiv F K N.pin.torus.toGrp K) h)
    obtain ⟨b, hb⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K N.pin.torus.toGrp _).mpr hfix
    obtain ⟨a, rfl⟩ := (rationalCoeffEquiv F N.pin.torus.toGrp).surjective b
    refine ⟨a, (rationalCoeffEquiv F N.group).injective (GaloisPoint.extend_injective F K N.group ?_)⟩
    rw [← N.include_extend, hb]
    exact (congrArg N.includePoint
      ((Lie.affineBaseChangeEquiv F K N.pin.torus.toGrp K).symm_apply_apply t)).trans ht
  · rintro ⟨a, rfl⟩
    exact ⟨_, N.include_extend a⟩

/-- Character values on the split torus form a multiplicative functional. -/
def values (t : Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K) :
    Multiplicative N.datum.X →* Kˣ :=
  (Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom).comp
    (characterLattice.pointCharacters N.pin.toSplitPinning.torus _ t)

end DiagramPinned

namespace LiePinnedIntegral

variable {N} {L : Type} [Field L] [Algebra F L] [IsGalois F L] [IsGalois F K]
  [Algebra L K] [IsScalarTower F L K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {O : LocalField.TopologicalData F L}
  {H : LocalFieldIntegralModel F N.group} (B : LiePinnedIntegral O N H)

/-- Coordinates of a pinned point in the geometric lattice of the integral torus. -/
def point (t : Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K) :
    LieLatticePoints (galoisMap F L K) K (N.twist B.split_L).weights :=
  (coords _ _ _).symm (N.values t)

theorem incl_point (t : Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K) :
    incl O H B.torus (N.twist B.split_L).weights B.basis K (B.point t) = N.includePoint t := by
  obtain ⟨s, hs, hv⟩ := B.compare (fun j => N.values t (ofAdd (B.basis j)))
  have e : (MonoidHom.toAdditiveRight (N.values s)).toIntLinearMap =
      (MonoidHom.toAdditiveRight (N.values t)).toIntLinearMap :=
    B.basis.ext (fun i => congrArg Additive.ofMul (hv i))
  have he : s = t := eq_of_characterValue_eq N.pin.isSplitTorus
    (fun χ => congrArg Additive.toMul (DFunLike.congr_fun e χ))
  subst s
  exact hs

theorem range_eq : (incl O H B.torus (N.twist B.split_L).weights B.basis K).range =
    N.includePoint.range := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨t, ht, _⟩ := B.compare (fun j =>
      coords _ _ (N.twist B.split_L).weights a (ofAdd (B.basis j)))
    exact ⟨t, ht.symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, B.incl_point t⟩

theorem integralTorus_eq [IsAffine N.group.X.left] :
    integralTorus O H B.torus (N.twist B.split_L).weights B.basis K = N.integralPoints H := by
  rw [integralTorus, B.range_eq]
  ext x
  exact and_congr_right fun _ => N.mem_range_includePoint x

variable [IsAffine N.group.X.left]

/-- Use the model coordinates on exactly the integral points in the rational torus. -/
def fromPinned : N.integralPoints H ≃*
    integralTorus O H B.torus (N.twist B.split_L).weights B.basis K :=
  MulEquiv.subgroupCongr B.integralTorus_eq.symm

theorem coordinates_eq (g : N.integralPoints H)
    (t : Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K)
    (ht : N.includePoint t = GaloisPoint.extend F K N.group (rationalCoeffEquiv F N.group g.val)) :
    coordinates O H B.torus (N.twist B.split_L).weights B.basis K B.closed (B.fromPinned g) =
      B.point t := by
  apply incl_injective O H B.torus (N.twist B.split_L).weights B.basis B.closed
  rw [incl_coordinates, B.incl_point, ht]
  rfl

end LiePinnedIntegral
end Langlands.Endoscopy.Weighted
