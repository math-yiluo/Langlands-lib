import Langlands.Endoscopy.Weighted.DiagramTangentTower
import Langlands.Endoscopy.Weighted.DiagramRationalMatch

/-! # The torus match at different splitting fields -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard LocalDuality CharZeroLocalField
open CentralProjection

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

section Tests
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F L K : Type} [Field F] [Field K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} (R : DiagramRootChart C K S)

namespace DiagramRootChart
variable [Field L] [Algebra F L] [Algebra L K] [IsScalarTower F L K]
  [IsGalois F L] [IsGalois F K]
  (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)

/-- The signed test includes the negative sign for roots with a half-root. -/
theorem descend_sign (g : rationalPoints S.toGrp) (i : D.I) (ξ : D'.X) :
    (((R.descend hS).point g ξ).toMul : L) = diagramRootSign C L i ↔
      ((R.point g ξ).toMul : K) = diagramRootSign C K i := by
  have hs : algebraMap L K (diagramRootSign C L i) = diagramRootSign C K i := by
    unfold diagramRootSign
    split <;> simp
  rw [R.descend_point hS, ← hs, (algebraMap L K).injective.eq_iff]

theorem descend_roots (ε : rationalPoints S.toGrp) :
    HasDiagramCentralizerRoots C ((R.descend hS).point ε) ↔
      HasDiagramCentralizerRoots C (R.point ε) := by
  simp only [HasDiagramCentralizerRoots, R.descend_sign hS]

theorem descend_regular (g : rationalPoints S.toGrp) :
    DiagramGroupRegular C ((R.descend hS).point g) ↔ DiagramGroupRegular C (R.point g) := by
  simp only [DiagramGroupRegular, ne_eq, R.descend_sign hS]

end DiagramRootChart

variable [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The rational inputs with the two signed tests made in the geometric chart. -/
structure DiagramGeometricMatch (R : DiagramRootChart C K S) where
  bound : WaldspurgerGroupBound F S.toGrp
  ε : rationalPoints S.toGrp
  X : Additive (lieKernel S.toGrp F)
  g : rationalPoints S.toGrp
  nilpotent : IsTopNilpotent S.toGrp X
  exponential : IsLieExponential S.toGrp X g
  roots : HasDiagramCentralizerRoots C (R.point ε)
  regular : DiagramGroupRegular C (R.point (ε * g))

variable {R} [NormedField L] [Algebra F L] [Algebra L K] [IsScalarTower F L K]
  [IsGalois F L] [IsGalois F K] (M : DiagramGeometricMatch R)
  (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
  (hc : Continuous (algebraMap F L))

/-- Retain the same three rational inputs over the chosen splitting field. -/
def DiagramGeometricMatch.descend : DiagramRationalMatch (R.descend hS) where
  continuous := hc
  split := hS
  bound := M.bound
  ε := M.ε
  X := M.X
  g := M.g
  nilpotent := M.nilpotent
  exponential := M.exponential
  roots := (R.descend_roots hS _).mpr M.roots
  regular := (R.descend_regular hS _).mpr M.regular

end Tests

namespace DiagramTorusMatch
open ShiftedClass
open private DiagramTorusMatch.first_eq from Langlands.Endoscopy.Weighted.DiagramFiniteShift

variable {F L N K : Type} [Field F] [NormedField L] [Field K] [Algebra F L] [Algebra F K]
  [Algebra L K] [IsScalarTower F L K] [IsGalois F L] [IsGalois F K]
  {m a h b g p : DiagramPinned F K} {X : DiagramLieData m a h b g}
  {I : DiagramInnerData X p} {S : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {R : DiagramRootChart I.lattice K S}
  {hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp}
  (t : DiagramTorusMatch (R.descend hS))

/-- The first coordinates recover the differentials on the original field of the chart. -/
theorem geometric_coord (ξ : m.datum.X) :
    torusDifferential K S (R.coord ξ) t.X = diagramToralPoint m.datum K
      (diagramFirstCoordinates K I.maps (geometric K t.x, geometric K t.y)) ξ := by
  rw [← R.descend_coord hS ξ, DiagramRootChart.extend_differential, t.coord]
  change _ = diagramToralPoint m.datum K
    (diagramFirstCoordinates K X.T (geometric K t.x, geometric K t.y)) ξ
  rw [DiagramTorusMatch.first_eq t]
  exact (DFunLike.congr_fun (extend_toral (K := K) m.datum
    (diagramFirstCoordinates L I.maps (t.x, t.y))) ξ).symm

variable [CharZero K] [NormedField N] [Algebra F N] [Algebra N K]
  [IsScalarTower F N K] [IsGalois F N]
  {hN : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj S).toGrp}
  (u : DiagramTorusMatch (R.descend hN)) (hu : t.X = u.X)

include hu in
theorem geometric_first_eq : (geometric K t.x, geometric K t.y) =
    (geometric K u.x, geometric K u.y) := by
  refine (R.exists_unique_first X.first X.second t.X).unique t.geometric_coord ?_
  rw [hu]
  exact u.geometric_coord

include hu in
/-- Compare the coordinates over any two splitting fields in a common extension. -/
theorem geometric_second_eq : (t.barDerived, t.barCenter, t.ambientCenter) =
    (u.barDerived, u.barCenter, u.ambientCenter) := by
  obtain ⟨⟨s, z⟩, hs, -⟩ := (diagramCenters X.T X.P X.C X.first X.second K).2.2.exists
  rw [← t.geometric_splitting hs, ← u.geometric_splitting hs]
  exact congrArg (Prod.map s z) (t.geometric_first_eq u hu)

include hu in
theorem geometric_parameter_eq : t.geometricBarred = u.geometricBarred ∧
    t.ambientCenter = u.ambientCenter := by
  have e := t.geometric_second_eq u hu
  exact ⟨congrArg (fun q => X.barredPoint q.1 q.2.1) e,
    congrArg (fun q => q.2.2) e⟩

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
