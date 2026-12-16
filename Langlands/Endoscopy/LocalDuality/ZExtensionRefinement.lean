import Langlands.Endoscopy.LocalDuality.TorusCup
import Langlands.GroupScheme.ZExtensionRefinementStatement

/-! # Refinement of compatible z-extension lifts -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

universe u

/-- Domination for a morphism with a prescribed pair of compatible lifts
in locally constant Galois cohomology. -/
def ZExtensionRefinementStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G H : GroupScheme (Spec (CommRingCat.of F))) (f : G ⟶ H)
    (z : ZExtension G) (t : ZExtension H) (x : SchemeH1 F K z.H) (y : SchemeH1 F K t.H),
    schemeH1Map F K f (schemeH1Map F K z.p x) = schemeH1Map F K t.p y →
    ∃ (w : ZExtension G) (r : w.H ⟶ z.H) (s : w.H ⟶ t.H),
      r ≫ z.p = w.p ∧ s ≫ t.p = w.p ≫ f ∧
        ∃ a : SchemeH1 F K w.H, schemeH1Map F K r a = x ∧ schemeH1Map F K s a = y

end Langlands.Endoscopy.LocalDuality
