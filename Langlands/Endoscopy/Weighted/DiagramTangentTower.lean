import Langlands.Endoscopy.Weighted.DiagramRootDescent
import Langlands.Endoscopy.Weighted.DiagramTorusRealization
import Langlands.Endoscopy.Weighted.DiagramFiniteShift
import Langlands.Endoscopy.Weighted.ShiftedPinnedChart
import Langlands.Endoscopy.Weighted.SplittingFieldTower
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # Geometric realization of a torus match over a splitting field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard LocalDuality GeometricLie

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace DiagramRootChart
variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] [Algebra F K]
  [Algebra L K] [IsScalarTower F L K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
  (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S))

theorem extend_differential (X : Additive (lieKernel S.toGrp F)) :
    torusDifferential K S (extendCharacters K h χ) X =
      algebraMap L K (torusDifferential L S χ X) := by
  have e := SplittingFieldLift.toralCoordinate_tower F L K S χ
    (lieKernelMap S.toGrp (Algebra.ofId F L) X.toMul)
  have hc : (IsScalarTower.toAlgHom F L K).comp (Algebra.ofId F L) = Algebra.ofId F K :=
    Subsingleton.elim _ _
  rw [← lieKernelMap_comp, hc] at e
  exact e

private def atField (E : Type) [Field E] [Algebra F E] (g : rationalPoints S.toGrp) :
    Lie.AffinePoints ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp E :=
  rationalCoeffEquiv E (baseChanged F E S.toGrp) (rationalExtend F E S.toGrp g)

private theorem atField_tower (g : rationalPoints S.toGrp) :
    (Lie.affineBaseChangeEquiv F L S.toGrp K).symm
      (Lie.affineBaseChangeEquiv F K S.toGrp K (atField K g)) =
        Lie.affineMap ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp
          (Algebra.ofId L K) (atField L g) := by
  let u := rationalCoeffEquiv L (baseChanged F L S.toGrp) (rationalExtend F L S.toGrp g)
  let v := rationalCoeffEquiv K (baseChanged F K S.toGrp) (rationalExtend F K S.toGrp g)
  change (Lie.affineBaseChangeEquiv F L S.toGrp K).symm
      (Lie.affineBaseChangeEquiv F K S.toGrp K v) =
        Lie.affineMap (baseChanged F L S.toGrp) (Algebra.ofId L K) u
  apply (Lie.affineBaseChangeEquiv F L S.toGrp K).injective
  rw [MulEquiv.apply_symm_apply, Lie.affineBaseChangeEquiv_naturality]
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, Lie.affineMap_apply, Over.comp_left,
    Lie.affineBaseChangeEquiv_left]
  dsimp only [v, u]
  rw [rationalCoeffEquiv_left, rationalCoeffEquiv_left, rationalExtend_fst, rationalExtend_fst]
  change baseMap F K ≫ g.left = baseMap L K ≫ baseMap F L ≫ g.left
  rw [← Category.assoc, baseMap_tower]

private theorem atField_val (g : rationalPoints S.toGrp) :
    torusValue L S χ g = (Lie.characterValue χ (atField L g)).val := rfl

private theorem tower_char : extendCharacters K h χ =
    StarActionFiniteStage.towerCharacterOf (algebraBaseMap F L) (algebraBaseMap L K)
      S (algebraBaseMap F K) (algebraBaseMap_comp_algebraBaseMap F L K) χ := rfl

private theorem coeff_val (z : Lˣ) :
    (Units.map (Algebra.ofId L K).toRingHom.toMonoidHom z).val = algebraMap L K z.val := rfl

set_option maxHeartbeats 250000 in
theorem extend_value (g : rationalPoints S.toGrp) :
    torusValue K S (extendCharacters K h χ) g = algebraMap L K (torusValue L S χ g) := by
  rw [tower_char, atField_val, atField_val]
  have e := SplittingFieldLift.characterValue_tower F L K S χ (atField K g)
  rw [e, atField_tower, CoordinateWeights.characterValue_affineMap, coeff_val]

variable [IsGalois F L] [IsGalois F K]
  {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} (R : DiagramRootChart C K S)

include h in
theorem descend_point (g : rationalPoints S.toGrp) (ξ : D'.X) :
    ((R.point g ξ).toMul : K) = algebraMap L K (((R.descend h).point g ξ).toMul : L) := by
  change torusValue K S (R.coord ξ) g = _
  rw [← R.descend_coord h ξ]
  exact extend_value h _ g

end DiagramRootChart

namespace DiagramTorusMatch
open ShiftedClass
variable {F L K : Type} [Field F] [NormedField L] [Field K] [Algebra F L] [Algebra F K]
  [Algebra L K] [IsScalarTower F L K] [IsGalois F L] [IsGalois F K]
  {m a h b g p n : DiagramPinned F K} {X : DiagramLieData m a h b g}
  {I : DiagramInnerData X p} {S : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {R : DiagramRootChart I.lattice K S}
  {hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp}
  (t : DiagramTorusMatch (R.descend hS))
  (r : DiagramTorusRealization m R.coord)

/-- The rational tangent vector, embedded by the geometric realization,
has the stable class obtained by extending both first coordinates. -/
theorem mem_geometricSource : Lie.targetMapLinear r.j F t.X ∈
    stableToralClass m.pin t.geometricSource := by
  apply r.mem
  intro ξ
  rw [← R.descend_coord hS ξ, DiagramRootChart.extend_differential, t.coord]
  have hf : diagramFirstCoordinates K X.T (geometric K t.x, geometric K t.y) =
      extendCoordinates L K m.datum.Y (diagramFirstCoordinates L I.maps (t.x, t.y)) := by
    change diagramFirstCoordinates K X.T
      (extendCoordinates L K _ t.x, extendCoordinates L K _ t.y) = _
    simp only [diagramFirstCoordinates, LinearMap.coprod_apply, extend_baseChange, map_add]
    rfl
  change _ = diagramToralPoint m.datum K (diagramFirstCoordinates K X.T
    (geometric K t.x, geometric K t.y)) ξ
  rw [hf, extend_toral]
  rfl

variable [CharZero F] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
  [FiniteDimensional F L] [IsAlgClosure F K]

/-- Choose the barred representative and central shift attached to the
actual image of the rational source vector. -/
def realizedShift (D : DiagramShiftData I n) (hb : IsQuasiSplit b.group) :
    t.FiniteShift D (Lie.targetMapLinear r.j F t.X) :=
  (t.exists_finiteShift D _ hb (t.mem_geometricSource r)).some

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
