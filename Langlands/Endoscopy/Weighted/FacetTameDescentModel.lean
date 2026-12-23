import Langlands.Endoscopy.Weighted.FacetTameDescent
import Langlands.Endoscopy.Weighted.FacetGeometricGrading

/-! # The descended geometric model and the geometric compatibility -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace GeometricGrading

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}

/-- The automorphism `θ` preserves the split torus and acts on its geometric
points as a tame operator with trivial Galois part: a torus point `h` goes to
a torus point `h'` with `χ(h) = (t.weight τ χ)(h')` for every character `χ`.
This is the convention of `Chart.Realizes` for the inertia. -/
def InertiaTorus (Γ : GeometricGrading t v w) : Prop :=
  ∃ τ : TameOperator k, τ.gamma = 1 ∧
    ∀ h : Lie.AffinePoints Γ.S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
      ∃ h' : Lie.AffinePoints Γ.S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
        Γ.S.autPoints Γ.θ (Γ.S.point h) = Γ.S.point h' ∧ ∀ χ : D.X,
          (Lie.characterValue (Γ.S.L.weight χ) h : AlgebraicClosure k) =
            (Lie.characterValue (Γ.S.L.weight (t.weight τ χ)) h' : AlgebraicClosure k)

/-- The twisted Frobenius `φ ∘ Frob` preserves the split torus and acts on its
geometric points as the Frobenius operator of the transport:
`Frob (χ(h)) = (t.weight (frobeniusOperator k) χ)(h')`. -/
def FrobeniusTorus (Γ : GeometricGrading t v w) : Prop :=
  ∀ h : Lie.AffinePoints Γ.S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
    ∃ h' : Lie.AffinePoints Γ.S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
      Γ.twistPoints (arithmeticFrobenius k • Γ.S.point h) = Γ.S.point h' ∧ ∀ χ : D.X,
        arithmeticFrobenius k (Lie.characterValue (Γ.S.L.weight χ) h : AlgebraicClosure k) =
          (Lie.characterValue (Γ.S.L.weight (t.weight (frobeniusOperator k) χ)) h' :
            AlgebraicClosure k)

/-- A standard geometric grading: `θ` and the twisted Frobenius act on the
split torus through the transport at the level of points, not only on the
Lie algebra. -/
structure Standard (Γ : GeometricGrading t v w) : Prop where
  inertia : Γ.InertiaTorus
  frobenius : Γ.FrobeniusTorus

end GeometricGrading

/-- The chart-free model condition: the grading descends a standard
geometric grading for the given words. -/
def geometricModel : TameModelCondition.{i,x,y,r} where
  holds := @fun _ _ _ _ _ _ t v w _ L =>
    ∃ Γ : GeometricGrading t v w, Γ.Standard ∧ L.Descends Γ

/-- The geometric compatibility of a chart and a grading: the grading
descends a geometric grading for words that also normalize the chart. The
reduction does not enter. -/
def geometricCompatibility : TameCompatibility.{i,x,y,r,u} where
  holds := @fun D _ _ _ _ _ _ _ _ _ _ _ _ C t v _ _ _ L =>
    ∃ (W : Set D.I) (w : Words W) (Γ : GeometricGrading t v w), C.NormalizedBy w ∧ L.Descends Γ

/-- At positions with tame root values, a standard geometric grading exists
for every transport realized by a chart normalized by the words. -/
def StandardGeometricGradingStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∃ Γ : GeometricGrading t v w, Γ.Standard

/-- At positions with tame root values, every geometric grading descends to
a grading of some residual group over the residue field. -/
def GeometricDescentStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ Γ : GeometricGrading t v w, ∃ (M : Residual t v) (L : M.Grading), L.Descends Γ

/-- At positions with tame root values, the full fixer of a chart normalized
by the words and realizing the transport reduces onto every residual group
whose grading descends a standard geometric grading for these words. -/
def GeometricReductionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) (Γ : GeometricGrading t v w), Γ.Standard →
      ∀ {M : Residual t v} (L : M.Grading), L.Descends Γ → Nonempty (f.Reduction M)

/-- The split clause for the geometric model: if the torus of the chart
contains a maximal split torus, every grading that descends a standard
geometric grading satisfies `Grading.Split`. -/
def GeometricSplitStatement : Prop :=
  TameSplitStatement.{i,x,y,r,u} geometricModel.{i,x,y,r}

/-- The geometric model exists once standard geometric gradings exist and
descend. -/
theorem geometricModel_of_pieces (hS : StandardGeometricGradingStatement.{i,x,y,r,u})
    (hD : GeometricDescentStatement.{i,x,y,r,u}) :
    TameModelStatement.{i,x,y,r,u} geometricModel := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hCw htC hv ht
  obtain ⟨Γ, hΓ⟩ := hS hp hr hCw htC hv ht
  obtain ⟨M, L, hL⟩ := hD hp hr hCw htC hv ht Γ
  exact ⟨M, L, Γ, hΓ, hL⟩

/-- The reduction onto the geometric model yields the geometric compatibility. -/
theorem geometricChart_of_reduction (hR : GeometricReductionStatement.{i,x,y,r,u}) :
    TameChartStatement geometricModel geometricCompatibility.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hCw htC hv ht f M L hL
  obtain ⟨Γ, hΓ, hd⟩ := hL
  obtain ⟨U⟩ := hR hp hr hCw htC hv ht f Γ hΓ L hd
  exact ⟨U, W, w, Γ, hCw, hd⟩

/-- The tame descent for the geometric compatibility in both field universes
follows from the existence of standard geometric gradings, their Frobenius
descent, the reduction of the full fixer of a chart onto the descended model
in each universe, and the split clause. -/
theorem tameDescent_of_geometric (hS : StandardGeometricGradingStatement.{i,x,y,r,u})
    (hD : GeometricDescentStatement.{i,x,y,r,u}) (hR : GeometricReductionStatement.{i,x,y,r,u})
    (hR' : GeometricReductionStatement.{i,x,y,r,u'})
    (hSp : GeometricSplitStatement.{i,x,y,r,u}) :
    TameDescentStatement geometricCompatibility.{i,x,y,r,u} geometricCompatibility.{i,x,y,r,u'} :=
  tameDescent_of_model geometricModel _ _ (geometricModel_of_pieces hS hD)
    (geometricChart_of_reduction hR) (geometricChart_of_reduction hR') hSp

end Langlands.Endoscopy.Weighted.Facet
