import Langlands.Endoscopy.Weighted.OrdinaryScalarPointMap
import Langlands.Endoscopy.Weighted.OrdinaryCoverAlignment
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport

/-! # A single conjugated projection for the two pinnings -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie Opposite
open LocalDuality TransferFactor
open scoped CategoryTheory.MonObj
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 10000

variable {F E K : Type u} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (φ : E ≃ₐ[F] K) (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    (d : GaloisPinningData F K a.cover) (p : GaloisPinningData F E G)
    {c : p.base.support → ℤ} (r : KostantRootMaps p.toSplitPinning c)

local notation "P" => p.toSplitPinning
local notation "D" => d.toSplitPinning
local notation "πK" => coverPoints F K a
local notation "πE" => coverPoints F E a

/-- A comparison with the actual cover projection, including the adjustment
matching the chosen positive simple points. -/
structure PinnedProjection where
  m : Lie.AffinePoints a.cover K
  M : RootPointMap D P φ.symm.toRingEquiv
  t : rationalPoints d.toSplitPinning.torus.toGrp
  aligned : ∀ i, SimpleRootComparison D r φ.symm.toRingEquiv (M.adjust t) i (M.base i)
  points : ∀ y, Lie.affineMap G φ.toAlgHom (basePoints F E G (M.adjust t y)) =
    πK (m * basePoints F K a.cover y * m⁻¹)

namespace PinnedProjection

omit [IsAffineHom G.X.hom] [IsAffineHom a.cover.X.hom] in
private theorem map_cover (x : Lie.AffinePoints a.cover E) :
    Lie.affineMap G φ.toAlgHom (πE x) = πK (Lie.affineMap a.cover φ.toAlgHom x) := by
  change _ ≫ x ≫ _ = (_ ≫ x) ≫ _
  rw [Category.assoc]

omit [IsAffineHom G.X.hom] [IsAffineHom a.cover.X.hom] in
private theorem map_back (x : Lie.AffinePoints a.cover K) :
    Lie.affineMap a.cover φ.toAlgHom (Lie.affineMap a.cover φ.symm.toAlgHom x) = x := by
  rw [← Lie.affineMap_comp,
    show φ.toAlgHom.comp φ.symm.toAlgHom = AlgHom.id F K from AlgHom.ext φ.apply_symm_apply,
    Lie.affineMap_id]

private theorem exists_map :
    ∃ (g : Lie.AffinePoints a.cover K) (M : RootPointMap D P φ.symm.toRingEquiv),
      ∀ y, Lie.affineMap G φ.toAlgHom (basePoints F E G (M.f y)) =
        πK (g * basePoints F K a.cover y * g⁻¹) := by
  obtain ⟨Q, N, hn⟩ := RootPointMap.exists_scalar d φ.symm
  obtain ⟨z, L, hl⟩ := RootPointMap.exists_projection Q.toSplitPinning P _ _ (a.isCover.fieldBaseChange E)
  let g := basePoints F E a.cover z
  refine ⟨Lie.affineMap a.cover φ.toAlgHom g, N.trans L, fun y => ?_⟩
  have he (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F E)).obj a.cover)) :
      basePoints F E G (L.f x) = πE (g * basePoints F E a.cover x * g⁻¹) := by
    rw [hl, ← Functor.map_comp, Splitting.basePoints_map]
    simp only [map_mul, map_inv, g, coverPoints]
  change Lie.affineMap G φ.toAlgHom (basePoints F E G (L.f (N.f y))) = _
  rw [he, hn, map_cover]
  simp only [map_mul, map_inv, map_back]

/-- Existence over two algebraically closed coefficient fields of characteristic zero. -/
theorem nonempty [CharZero K] [CharZero E] [IsAlgClosed K] [IsAlgClosed E] :
    Nonempty (PinnedProjection φ a d p r) := by
  obtain ⟨g, M, hg⟩ := exists_map φ a d p
  obtain ⟨t, ht⟩ := M.exists_adjustment r
  let s := rationalPoints.map d.toSplitPinning.inclusion t
  refine ⟨g * basePoints F K a.cover s, M, t, ht, fun y => ?_⟩
  change Lie.affineMap G φ.toAlgHom (basePoints F E G (M.f (s * y * s⁻¹))) = _
  rw [hg]
  simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]

variable {φ a d p r} (A : PinnedProjection φ a d p r)

def correction [CharZero E] : CorrectionMap D r φ.symm.toRingEquiv := A.M.correction r A.t A.aligned

omit [IsAffineHom G.X.hom] in
private theorem constant_base (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F E)).obj G)) :
    Lie.affineBaseChangeEquiv F E G E
      (((GroupScheme.baseChange (algebraBaseMap F E)).obj G).constantPoint x
        ((algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E E)))) = basePoints F E G x := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, Splitting.basePoints_left, GroupScheme.constantPoint,
    Over.comp_left]
  change ((Spec.map (𝟙 (CommRingCat.of E)) ≫ x.left) ≫ _) = _
  simp

theorem correction_points [CharZero E] (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover)) :
    Lie.affineMap G φ.toAlgHom (Lie.affineBaseChangeEquiv F E G E (A.correction.f y)) =
      πK (A.m * basePoints F K a.cover y * A.m⁻¹) := by
  exact (congrArg (Lie.affineMap G φ.toAlgHom) (constant_base (A.M.adjust A.t y))).trans (A.points y)

end PinnedProjection
end Langlands.Endoscopy.Weighted
