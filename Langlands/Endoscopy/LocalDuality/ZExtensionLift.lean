import Langlands.Endoscopy.LocalDuality.RegularKernel
import Langlands.Endoscopy.LocalDuality.TorusCup

/-! # Lifting two Galois cohomology classes to one z-extension -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme

universe u

/-- The extension can depend on both classes. The field can have arbitrary
characteristic, and the cohomology uses separable closure points. -/
def ZExtensionLiftStatement : Prop :=
  RegularZExtensionStatement.{u} →
    ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
      (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
      ∀ x y : SchemeH1 F K G, ∃ z : ZExtension G,
        x ∈ Set.range (schemeH1Map F K z.p) ∧ y ∈ Set.range (schemeH1Map F K z.p)

end Langlands.Endoscopy.LocalDuality
