import Langlands.Geometry.Building.TameDescent.WeilTorusCentralizer
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.AlgebraicGeometry.PointTopology.WeilRestrictionClosedImmersionProof

/-! # The torus centralizer after Weil restriction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Geometry.Building

section Closedness

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  {G H : GroupScheme (Spec (CommRingCat.of l))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

/-- Weil restriction of a closed homomorphism of affine groups is closed. -/
theorem isClosedSubgroup_weilMap (f : G ⟶ H) (hf : IsClosedSubgroup f) :
    IsClosedSubgroup (AffineWeil.map k l f) := by
  have : IsClosedImmersion f.hom.hom.left := hf
  have hEq : (AffineWeil.map k l f).hom.hom =
      affineWeilRestrictionMap k l f.hom.hom := by
    let A := AffineWeil.coordinateAlgebra k l G
    let x : (AffineWeil.groupScheme k l G).affinePoints (CommAlgCat.of k A) := 𝟙 _
    have h₁ := AffineWeil.map_affinePoints k l f A x
    have h₂ := affineWeilRestrictionPointEquiv_natural k l A f.hom.hom x
    rw [← AffineWeil.pointsEquiv_eq, ← AffineWeil.pointsEquiv_eq] at h₂
    have he := (AffineWeil.pointsEquiv k l H A).injective (h₁.trans h₂.symm)
    change (𝟙 _ ≫ (AffineWeil.map k l f).hom.hom) =
      𝟙 _ ≫ affineWeilRestrictionMap k l f.hom.hom at he
    simpa only [Category.id_comp] using he
  change IsClosedImmersion (AffineWeil.map k l f).hom.hom.left
  rw [hEq]
  exact affineWeilRestrictionMap_isClosedImmersion k l f.hom.hom

end Closedness

section Centralizers

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  [IsGalois k l] [Infinite k] {G ZG : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom ZG.X.hom] [LocallyOfFiniteType ZG.X.hom]

private instance affine_baseChanged (U : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom U.X.hom] : IsAffine (baseChanged k l U).X.left :=
  isAffine_of_isAffineHom (baseChanged k l U).X.hom

local notation "H" => weilRestriction k l (baseChanged k l G)
local notation "W" => weilRestriction k l (baseChanged k l ZG)

/-- The centralizer of the split torus containing the ground-field split torus is
the Weil restriction of the scalar-extended original centralizer. -/
theorem exists_weilCentralizerIso
    {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : S.toGrp ⟶ G) (w : T.toGrp ⟶ H)
    (hi : IsSplitTorus S.toGrp) (hw : IsSplitTorus T.toGrp)
    (jG : ZG ⟶ G) (hZG : IsTorus ZG)
    (hjG : (torusCentralizer i).IsRepresentedBy jG) (hjGc : IsClosedSubgroup jG)
    {ZH : GroupScheme (Spec (CommRingCat.of k))} (jH : ZH ⟶ H) (hZH : IsTorus ZH)
    (hjH : (torusCentralizer w).IsRepresentedBy jH) (hjHc : IsClosedSubgroup jH)
    (c : G ⟶ H) (hc : ∀ x, weilRationalPointsEquiv k l (baseChanged k l G)
        (rationalPoints.map c x) = rationalExtend k l G x)
    (f : S.toGrp ⟶ T.toGrp) (hf : f ≫ w = i ≫ c) :
    ∃ eTor : ZH ≅ W,
      eTor.hom ≫ AffineWeil.map k l ((GroupScheme.baseChange (baseMap k l)).map jG) = jH := by
  let jL := (GroupScheme.baseChange (baseMap k l)).map jG
  let p : W ⟶ H := AffineWeil.map k l jL
  let eG := weilRationalPointsEquiv k l (baseChanged k l G)
  let eZ := weilRationalPointsEquiv k l (baseChanged k l ZG)
  have hpc : IsClosedSubgroup p := isClosedSubgroup_weilMap k l jL (hjGc.baseChange _)
  have hpts (y : rationalPoints H) : y ∈ (torusCentralizer w).carrier _ ↔
      y ∈ (SubgroupFunctor.range p).carrier _ := by
    rw [mem_torusCentralizer_iff_weilPoint_mem_centralizerRange eG hi hjG hc hf hZG hw y]
    change (∃ z, rationalPoints.map jL z = eG y) ↔
      ∃ z, rationalPoints.map p z = y
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨eZ.symm z, eG.injective ?_⟩
      rw [AffineWeil.rationalPointsEquiv_map]
      exact (congrArg (rationalPoints.map jL) (eZ.apply_symm_apply z)).trans hz
    · rintro ⟨z, hz⟩
      refine ⟨eZ z, ?_⟩
      exact (AffineWeil.rationalPointsEquiv_map k l jL z).symm.trans (congrArg eG hz)
  have hZLt : IsTorus (baseChanged k l ZG) := hZG.baseChange
  have hZL : IsConnectedReductive (baseChanged k l ZG) :=
    hZLt.isConnectedReductive_of_fieldSplitting
  have hW : IsConnectedReductive W := isConnectedReductive_weilRestriction k l _ hZL
  have hZHr : IsConnectedReductive ZH := hZH.isConnectedReductive_of_fieldSplitting
  have : Smooth (W).X.hom := hW.smooth
  have : Smooth ZH.X.hom := hZHr.smooth
  have : IsReduced (W).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k
      (W).X.left (W).X.hom
  have : IsReduced ZH.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k
      ZH.X.left ZH.X.hom
  have hDW := (ConnectedUnirationality.infinite_reductive_isUnirational
    torusUnirationality _ hW).hasDenseRationalPoints
  have hDH := (ConnectedUnirationality.infinite_reductive_isUnirational
    torusUnirationality _ hZHr).hasDenseRationalPoints
  have heq : SubgroupFunctor.range p = torusCentralizer w := by
    rw [← hjH.2]
    refine le_antisymm (SubgroupFunctor.range_le_of_dense_rationalPoints hDW hjHc ?_)
      (SubgroupFunctor.range_le_of_dense_rationalPoints hDH hpc ?_)
    · rw [hjH.2]
      exact fun _ hy => (hpts _).mpr hy
    · rw [hjH.2]
      exact fun _ hy => (hpts _).mp hy
  have : Mono p.hom.hom.left := IsClosedSubgroup.mono hpc
  have hp : (torusCentralizer w).IsRepresentedBy p := ⟨Over.mono_of_mono_left p.hom.hom, heq⟩
  exact ⟨hjH.isoOfIsRepresentedBy hp, hjH.isoOfIsRepresentedBy_hom_comp hp⟩

end Centralizers

end Langlands.Geometry.Building
