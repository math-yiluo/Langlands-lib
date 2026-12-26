import Langlands.Endoscopy.Weighted.LeadingChambers

/-! # A Levi–Weyl element for the chambers at a leading centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open Classical
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false

/-- **A Levi–Weyl element carrying the split apartment of the centralizer into the ambient one.**
The desired element acts contragrediently on real cocharacters and sends every
remaining root to an ambient root. -/
def LeviWeylEmbeddingStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Admissible v₀ 0 →
  ∀ {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)},
  ∀ h : remainingRoots R Z ⊂ R, ∀ (o : Y.LeadingInput d Z)
    {u : Transport (remainingRoots R Z) k} {w₀ : ToralPoint D ℚ}
    {H : Inherited.Centralized o u w₀} {s : Transport R k}
    {g : GeometricLie.Points (SeparableClosure F) Y.M.G},
    u.Invariant e → u.Admissible w₀ 0 → s.Restricts u h.1 →
    (∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S) →
    H.Aligned h.1 s g →
    ∃ a ∈ leviWeyl D S,
      (∀ v ∈ u.flat e ∅,
        e.symm (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (e v)) ∈ t.flat e ∅) ∧
      ∀ j ∈ remainingRoots R Z, ∃ j' ∈ R, a (D.datum.root j) = D.datum.root j'

end Langlands.Endoscopy.Weighted.Facet
