import Langlands.Endoscopy.Weighted.FacetAveraging
import Langlands.Endoscopy.Weighted.FacetNormalization

/-! # The special compact in a rational Levi subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- A special position in an apartment remains special for a rational
Levi in the apartment. Its full compact is the intersection. -/
def LeviBaseStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R T : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → t.Position v₀ →
    ∀ {C : Chart R P} {L : Chart T P} {s : T ⊆ R} {l : L.G ⟶ C.G},
    C.Realizes t → C.NormalizedBy W → C.Restricts L s l →
    (∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ C.G) (j : L.G ⟶ Q),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup j ∧ j ≫ p = l) →
    ∀ G₀ : C.Base v₀, ∃ L₀ : L.Base v₀,
      L₀.model.integralPoints = G₀.model.integralPoints.comap (rationalPoints.map l)

variable {D : BasedDatum.{i,x,y}} {I R T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ} {N : ℕ}
  {C : Chart R P} {L : Chart T P} {s : T ⊆ R} {l : L.G ⟶ C.G}

/-- Reuse a prescribed integral model with the same integral points. -/
def Chart.Base.changeModel (G₀ : C.Base v₀) (M : IntegralModel ↥𝒪[F] F C.G)
    (hM : M.integralPoints = G₀.model.integralPoints) : C.Base v₀ where
  model := M
  special := G₀.special
  points g := by rw [hM, G₀.points]

/-- The pullback of the full fixer condition to a rational Levi. -/
theorem Chart.fixes_iff_of_leviBase (h : LeviBaseStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v₀) (hc : C.Realizes t) (hw : C.NormalizedBy W)
    (hs : C.Restricts L s l)
    (hl : ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ C.G) (j : L.G ⟶ Q),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup j ∧ j ≫ p = l)
    (G₀ : C.Base v₀) (g : rationalPoints L.G) :
    L.Fixes v₀ g ↔ C.Fixes v₀ (rationalPoints.map l g) := by
  obtain ⟨L₀, hL⟩ := h hp hr hv hc hw hs hl G₀
  rw [← L₀.points, ← G₀.points, hL]
  rfl

end Langlands.Endoscopy.Weighted.Facet
