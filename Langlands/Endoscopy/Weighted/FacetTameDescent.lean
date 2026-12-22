import Langlands.Endoscopy.Weighted.FacetModelTame

/-! # Tame descent from one chart-free residual model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- A condition on a reductive realization of a residual group that refers
only to the transport data, the position and the words producing the root
vectors, and to no chart over a local field. -/
structure TameModelCondition where
  holds : ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {t : Transport R k} {v : ToralPoint D ℚ}, Words W → ∀ {M : Residual t v}, M.Grading → Prop

/-- At positions with tame root values, some reductive realization of some
residual group satisfies the chart-free condition, as soon as one chart
normalized by the words realizes the transport data. -/
def TameModelStatement (G : TameModelCondition.{i,x,y,r}) : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∃ (M : Residual t v) (L : M.Grading), G.holds w L

/-- At positions with tame root values, the full fixer of every chart that is
normalized by the words and realizes the transport data reduces onto the
residual group of every realization satisfying the chart-free condition,
compatibly with that realization. -/
def TameChartStatement (G : TameModelCondition.{i,x,y,r})
    (K : TameCompatibility.{i,x,y,r,u}) : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) {M : Residual t v} (L : M.Grading), G.holds w L →
      ∃ U : f.Reduction M, K.holds f U L

/-- At positions with tame root values, every realization satisfying the
chart-free condition is split when some chart normalized by the words and
realizing the transport data has a torus containing a maximal split torus. -/
def TameSplitStatement (G : TameModelCondition.{i,x,y,r}) : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    (∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom S.toGrp.X.hom)
      (s : S.toGrp ⟶ C.G), IsMaximalSplitTorus s ∧
      ∀ z : GeometricLie.Points (SeparableClosure F) S.toGrp,
        ∃ a, z ≫ s.hom.hom = C.point a) →
    ∀ {M : Residual t v} (L : M.Grading), G.holds w L → L.Split

/-- The tame descent follows from a chart-free model, the reductions of the
full fixers of the two charts onto it, and the split clause for the first
chart: the model depends on the transport data, the position and the words
only, so one model serves both field universes. -/
theorem tameDescent_of_model (G : TameModelCondition.{i,x,y,r})
    (K : TameCompatibility.{i,x,y,r,u}) (K' : TameCompatibility.{i,x,y,r,u'})
    (hM : TameModelStatement.{i,x,y,r,u} G) (hC : TameChartStatement G K)
    (hE : TameChartStatement G K') (hS : TameSplitStatement.{i,x,y,r,u} G) :
    TameDescentStatement K K' := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hCw hEw htC htE hv ht f b
  obtain ⟨M, L, hL⟩ := hM hp hr hCw htC hv ht
  obtain ⟨U, hU⟩ := hC hp hr hCw htC hv ht f L hL
  obtain ⟨V, hV⟩ := hE hp hr hEw htE hv ht b L hL
  exact ⟨M, L, U, V, hU, hV, fun hs => hS hp hr hCw htC hv ht hs L hL⟩

end Langlands.Endoscopy.Weighted.Facet
