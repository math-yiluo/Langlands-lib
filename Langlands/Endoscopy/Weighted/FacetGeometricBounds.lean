import Langlands.Endoscopy.Weighted.FacetRootSlopes

/-! # Transport of split bounds by a geometric point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SubsystemMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

attribute [local instance] rootsFinite

/-- A geometric subgroup motion carries the ambient filtration to a filtration
with one offset per root. The offsets obey the root inequalities, have
nonnegative sum, and restrict to the given endpoint in the subsystem. -/
def GeometricBoundsStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {M : Chart S P} (W : Words U), C.NormalizedBy W →
  ∀ (h : S ⊆ R) (i : M.G ⟶ C.G), C.Restricts M h i →
  ∀ (v w : ToralPoint D ℚ) (u : Lie.AffinePoints M.G (SeparableClosure F)),
    (∀ d X, M.splitBound w d (adjoint M.G (SeparableClosure F) u X) ↔ M.splitBound v d X) →
    ∃ q : R → ℚ,
      (∀ a b : R, D.datum.root b = -D.datum.root a → q a + q b ≤ 0) ∧
      (∀ a b c : R, D.datum.root c = D.datum.root a + D.datum.root b → q a + q b ≤ q c) ∧
      (0 ≤ ∑ a : R, q a) ∧ (∀ a : S, q (Set.inclusion h a) = w (D.datum.root a)) ∧
      ∀ d X, rootBound C q d (adjoint C.G (SeparableClosure F) (u ≫ i.hom.hom) X) ↔
        C.splitBound v d X

end Langlands.Endoscopy.Weighted.Facet.SubsystemMotion
