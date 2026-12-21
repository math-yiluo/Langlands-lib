import Langlands.Endoscopy.Weighted.ToralOrbitClosed

/-! # Closed rational Lie orbits with maximal torus centralizer in either characteristic -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

attribute [local instance] actualDescentLieTop

universe u

/-- The full scheme centralizer being a maximal torus suffices for
closedness over any nonarchimedean local field. -/
def TorusCentralizerClosedStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ (x : Space G) (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j → (Lie.elementCentralizer G x.toMul).IsRepresentedBy j →
      IsClosed (orbit (rationalPoints G) x)

end Langlands.Endoscopy.Weighted.RationalLie
