import Langlands.Endoscopy.LocalDuality.FundamentalClasses

/-! # Torsion coinvariants under a z-extension -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme

universe u

/-- Projection is injective on the torsion in the coinvariants of the
algebraic fundamental group for every z-extension. -/
def ZExtensionClassesStatement : Prop :=
  TorusFundamentalStatement.{u} →
    ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
      (G : GroupScheme (Spec (CommRingCat.of F))) (z : ZExtension G),
      Function.Injective (reductiveClassesMap F K z.isZExtension.source_reductive
        z.isZExtension.target_reductive z.p)

end Langlands.Endoscopy.LocalDuality
