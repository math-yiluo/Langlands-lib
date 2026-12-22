import Langlands.Endoscopy.Weighted.FacetOrbitDepth
import Langlands.GroupScheme.SplitExistence.LieMatrix

/-! # Reduction of the orbit depth bound to charts built from words -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- The orbit depth bound for a chart whose root vectors are produced from
simple root vectors by the given words. -/
def WordOrbitDepthStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {M : Chart W P} {w : Words W} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → M.FromWords w →
    ∀ (v : ToralPoint D ℚ) (d : ℚ) (X : ToralPoint D (SeparableClosure F))
      (g : GeometricLie.Points (SeparableClosure F) M.G),
      M.splitBound v d (adjoint M.G (SeparableClosure F) g (M.expand (X, 0))) →
      ∀ χ, ((d : ℝ) : WithTop ℝ) ≤
        LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X χ)

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {E : Chart S P}

local notation "K" => SeparableClosure F

/-- The tangent map of a restriction carries a conjugate of a toral vector
of the smaller chart to the corresponding conjugate in the larger chart, in
coordinates by inserting zero on the omitted roots. -/
theorem Chart.Restricts.expand_symm_adjoint {h : S ⊆ R} {j : E.G ⟶ C.G}
    (hres : C.Restricts E h j) (X : ToralPoint D K) (g : GeometricLie.Points K E.G) :
    C.expand.symm (adjoint C.G K (g ≫ j.hom.hom) (C.expand (X, 0))) =
      ((E.expand.symm (adjoint E.G K g (E.expand (X, 0)))).1,
        insertRoots h (E.expand.symm (adjoint E.G K g (E.expand (X, 0)))).2) := by
  have h0 : Lie.targetMapLinear j K (E.expand (X, 0)) = C.expand (X, 0) := by
    rw [hres.expand]
    congr 2
    funext a
    simp [insertRoots]
  set Y := adjoint E.G K g (E.expand (X, 0))
  have h1 : Lie.targetMapLinear j K Y = C.expand ((E.expand.symm Y).1,
      insertRoots h (E.expand.symm Y).2) := by
    rw [← hres.expand]
    simp
  rw [← h0, ← SplitExistence.targetMapLinear_adjoint, h1, LinearEquiv.symm_apply_apply]

/-- Split depth bounds pass from a conjugate of a toral vector of the smaller
chart to the corresponding conjugate in the larger chart. -/
theorem Chart.Restricts.splitBound_adjoint {h : S ⊆ R} {j : E.G ⟶ C.G}
    (hres : C.Restricts E h j) {v : ToralPoint D ℚ} {d : ℚ} {X : ToralPoint D K}
    {g : GeometricLie.Points K E.G}
    (hb : E.splitBound v d (adjoint E.G K g (E.expand (X, 0)))) :
    C.splitBound v d (adjoint C.G K (g ≫ j.hom.hom) (C.expand (X, 0))) := by
  unfold Chart.splitBound
  rw [hres.expand_symm_adjoint X g]
  refine ⟨hb.1, fun a => ?_⟩
  by_cases ha : a.val ∈ S
  · simp only [insertRoots, ha, dite_true]
    exact hb.2 ⟨a.val, ha⟩
  · simp [insertRoots, ha]

/-- The orbit depth bound for charts built from words gives the bound for
every chart normalized by words. -/
theorem orbitDepth_of_words (hw : WordOrbitDepthStatement.{i,x,y,r,u}) :
    OrbitDepthStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w N hp hr hn v d X g hb χ
  obtain ⟨M, hRW, j, hM, hres⟩ := hn
  exact hw hp hr hM v d X (g ≫ j.hom.hom) (hres.splitBound_adjoint hb) χ

/-- A chart built from words is normalized by its own words, so the general
bound contains the bound for charts built from words. -/
theorem words_of_orbitDepth (h : OrbitDepthStatement.{i,x,y,r,u}) :
    WordOrbitDepthStatement.{i,x,y,r,u} := by
  intro D W k _ _ F _ _ _ _ A B P M w N hp hr hM v d X g hb χ
  exact h hp hr ⟨M, Set.Subset.refl W, 𝟙 M.G, hM, Chart.Restricts.refl M⟩ v d X g hb χ

end Langlands.Endoscopy.Weighted.Facet
