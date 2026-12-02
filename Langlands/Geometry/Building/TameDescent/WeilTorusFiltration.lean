import Langlands.Geometry.Building.TameDescent.WeilCentralizerRestriction
import Langlands.Geometry.Building.TameDescent.TorusFiltrationNorm
import Langlands.GroupScheme.Torus.GaloisNormUnit

/-! # The positive-depth torus comparison for tame descent -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace Langlands.Geometry.Building

section PointComparison

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The unit of affine Weil restriction is scalar extension under the canonical
comparison on rational points. -/
theorem weilRationalPointsEquiv_unit (x : rationalPoints G) :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    weilRationalPointsEquiv k l (baseChanged k l G)
      (rationalPoints.map (AffineWeil.unit k l G) x) = rationalExtend k l G x := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply (baseChangeCoeffEquiv k l G).injective
  rw [baseChangeCoeffEquiv_rationalExtend]
  let Gₗ := baseChanged k l G
  have hCoeff (y : rationalPoints Gₗ) :
      baseChangeCoeffEquiv k l G y =
        Lie.affineBaseChangeEquiv k l G l (rationalCoeffEquiv l Gₗ y) := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left]
  rw [hCoeff]
  have he (y : rationalPoints (weilRestriction k l Gₗ)) :
      rationalCoeffEquiv l Gₗ (weilRationalPointsEquiv k l Gₗ y) =
        AffineWeil.basePointsEquiv k l Gₗ (rationalCoeffEquiv k _ y) :=
    (rationalCoeffEquiv l Gₗ).apply_symm_apply _
  rw [he, rationalCoeffEquiv_map]
  have hu :
      AffineWeil.pointsEquiv k l Gₗ k
        (G.affinePointsTarget (AffineWeil.unit k l G) (CommAlgCat.of k k)
          (rationalCoeffEquiv k G x)) =
        AffineWeil.unitPointHom k l G (CommAlgCat.of k k) (rationalCoeffEquiv k G x) :=
    AffineWeil.unit_affinePoints k l G (CommAlgCat.of k k) (rationalCoeffEquiv k G x)
  change Lie.affineBaseChangeEquiv k l G l
    (AffineWeil.tensorUnitPointsEquiv k l Gₗ
      (AffineWeil.pointsEquiv k l Gₗ k
        (G.affinePointsTarget (AffineWeil.unit k l G) (CommAlgCat.of k k)
          (rationalCoeffEquiv k G x)))) = _
  rw [hu, AffineWeil.tensorUnitPointsEquiv_apply]
  change Lie.affineBaseChangeEquiv k l G l
    (Lie.affineMap (baseChanged k l G) (Algebra.TensorProduct.rid k l l).toAlgHom
      (affinePointsBaseChangeMulEquiv k l (l ⊗[k] k) G
        (Lie.affineMap G Algebra.TensorProduct.includeRight (rationalCoeffEquiv k G x)))) = _
  rw [Lie.affineBaseChangeEquiv_naturality k l G (Algebra.TensorProduct.rid k l l).toAlgHom,
    affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv]
  change Lie.affineMap G (GaloisNorm.tensorUnitMap k l)
    (Lie.affineMap G Algebra.TensorProduct.includeRight (rationalCoeffEquiv k G x)) = _
  rw [← Lie.affineMap_comp]
  have h : (GaloisNorm.tensorUnitMap k l).comp
      (Algebra.TensorProduct.includeRight : k →ₐ[k] l ⊗[k] k) = Algebra.ofId k l := by
    ext
  rw [h]
  rfl

end PointComparison

section Centralizers

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} {w : T.toGrp ⟶ H} {c : G ⟶ H} [Mono c.hom.hom]

/-- A point of the smaller group centralizes its torus if its image centralizes
the larger torus through which the embedded torus factors. -/
theorem mem_torusCentralizer_of_map_mem
    {f : S.toGrp ⟶ T.toGrp} (hf : f ≫ w = i ≫ c)
    {x : rationalPoints G} (hx : rationalPoints.map c x ∈ (torusCentralizer w).carrier _) :
    x ∈ (torusCentralizer i).carrier _ := by
  intro V a s
  have h := hx V a (s ≫ f.hom.hom)
  change Commute (a ≫ x ≫ c.hom.hom) ((s ≫ f.hom.hom) ≫ w.hom.hom) at h
  rw [Category.assoc, ← Grp.comp_hom_hom, hf, Grp.comp_hom_hom,
    ← Category.assoc a, ← Category.assoc s] at h
  apply (cancel_mono c.hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact h.eq

end Centralizers

section Filtration

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F

variable (L : Type u) [Field L] [Algebra (inertiaFixedField F) L]
  [FiniteDimensional (inertiaFixedField F) L]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (T U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine T.X.left] [IsAffine U.X.left]

local notation "H" => weilRestriction K L (baseChanged K L G)
local notation "evG" => weilRationalPointsEquiv K L (baseChanged K L G)

/-- The positive finite-depth centralizer subgroup in the Weil restriction
pulls back to the centralizer subgroup of the same depth over the base field. -/
def WeilTorusFiltrationComparisonStatement : Prop :=
  ∀ [IsGalois K L] [Infinite K] {S A : CommGroupScheme (Spec (CommRingCat.of K))}
    (i : S.toGrp ⟶ G) (w : A.toGrp ⟶ H),
    IsSplitTorus S.toGrp → IsSplitTorus A.toGrp →
    ∀ (jG : T.toGrp ⟶ G) (hT : IsTorus T.toGrp),
      (torusCentralizer i).IsRepresentedBy jG → IsClosedSubgroup jG →
    ∀ (jH : U.toGrp ⟶ H) (hU : IsTorus U.toGrp),
      (torusCentralizer w).IsRepresentedBy jH → IsClosedSubgroup jH →
    ∀ (c : G ⟶ H) [_hcm : Mono c.hom.hom],
      (∀ x, evG (rationalPoints.map c x) = rationalExtend K L G x) →
    ∀ (f : S.toGrp ⟶ A.toGrp), f ≫ w = i ≫ c →
      (Module.finrank K L).Coprime (ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))) →
    ∀ {r : ℝ≥0}, 0 < r →
      ((minimalCongruentPoints F U hU r).map (rationalPoints.map jH)).comap (rationalPoints.map c) =
        (minimalCongruentPoints F T hT r).map (rationalPoints.map jG)

/-- The torus comparison follows from the adjunction unit and the algebraic norm. -/
theorem weilTorusFiltration_comap_eq : WeilTorusFiltrationComparisonStatement F L (G := G) T U := by
  intro _ _ S A i w hi hw jG hT hjG hjGc jH hU hjH hjHc c hcm hc f hf hm r hr
  have hTr := hT.isConnectedReductive_of_fieldSplitting
  have : IsAffineHom T.toGrp.X.hom := hTr.isAffineHom
  have : Smooth T.toGrp.X.hom := hTr.smooth
  obtain ⟨e, he⟩ := exists_weilCentralizerIso K L i w hi hw jG hT hjG hjGc jH hU hjH hjHc c hc f hf
  let v : T ⟶ U := Additive.ofMul (AffineWeil.unit K L T.toGrp ≫ e.inv)
  let n : U ⟶ T := Additive.ofMul (e.hom ≫ GaloisNorm.norm K L T)
  let vK := rationalPoints.map (CommGroupScheme.groupHom v)
  let jL := (GroupScheme.baseChange (baseMap K L)).map jG
  let p := AffineWeil.map K L jL
  have hv : IsClosedSubgroup (CommGroupScheme.groupHom v) :=
    (show IsClosedSubgroup (AffineWeil.unit K L T.toGrp) from
      AffineWeil.isClosedImmersion_unit_of_field K L T.toGrp).comp_iso e.symm
  have hn (z : rationalPoints T.toGrp) :
      rationalPoints.map (CommGroupScheme.groupHom (v ≫ n)) z = z ^ Module.finrank K L := by
    change rationalPoints.map
      ((AffineWeil.unit K L T.toGrp ≫ e.inv) ≫ e.hom ≫ GaloisNorm.norm K L T) z = _
    rw [Category.assoc, e.inv_hom_id_assoc]
    exact GaloisNorm.unit_norm_rationalPoints K L T z
  have hFil := minimalCongruentPoints_comap_eq_of_norm F T U hT hU v n hv hm hn hr
  have hcomp (z : rationalPoints T.toGrp) :
      rationalPoints.map jH (vK z) = rationalPoints.map c (rationalPoints.map jG z) := by
    have hvj : CommGroupScheme.groupHom v ≫ jH = AffineWeil.unit K L T.toGrp ≫ p := by
      change (AffineWeil.unit K L T.toGrp ≫ e.inv) ≫ jH = _
      rw [← he, Category.assoc, e.inv_hom_id_assoc]
    apply (evG).injective
    rw [← rationalPoints.map_comp_apply, hvj, rationalPoints.map_comp_apply, hc]
    change evG (rationalPoints.map (AffineWeil.map K L jL) (rationalPoints.map
      (AffineWeil.unit K L T.toGrp) z)) = _
    rw [AffineWeil.rationalPointsEquiv_map, weilRationalPointsEquiv_unit]
    exact (rationalExtend_map K L jG z).symm
  have : Mono jH.hom.hom.left := IsClosedSubgroup.mono hjHc
  have : Mono jH.hom.hom := Over.mono_of_mono_left jH.hom.hom
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hx : rationalPoints.map c x ∈ (torusCentralizer w).carrier _ := by
      rw [← hjH.2]
      exact ⟨y, hyx⟩
    have hxG := mem_torusCentralizer_of_map_mem hf hx
    rw [← hjG.2] at hxG
    change x ∈ MonoidHom.range (rationalPoints.map jG) at hxG
    obtain ⟨z, rfl⟩ := hxG
    have hz : vK z = y := (cancel_mono jH.hom.hom).mp ((hcomp z).trans hyx.symm)
    have hz' : z ∈ (minimalCongruentPoints F U hU r).comap vK := by
      rw [Subgroup.mem_comap, hz]
      exact hy
    exact ⟨z, hFil.le hz', rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨vK z, hFil.ge hz, hcomp z⟩

end Filtration

end Langlands.Geometry.Building
