import Langlands.Stabilization.Spectral.AdelicCompactTypes

/-! # Uniform compact types of products of adelic test functions -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global

/-- Finite types for every test and common global types with fixed outer
factors, allowing the middle factor to be any test or the formal unit. -/
def AdelicTestTypesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (D : AdelicTwist F G) (K : AdelicLevels F G),
    (∀ f : D.Test, ∃ T : TestTypes D.K, T.Contains D.infiniteCompact f.val) ∧
    (∀ f : D.Test, ∃ T : TestTypes (K.full D), T.Contains (K.full D).subtype f.val) ∧
    ∀ h k : D.Test, ∃ T : TestTypes (K.full D),
      T.Contains (K.full D).subtype (Hecke.convolutionIntegral Measure.haar h.val k.val) ∧
      ∀ g : D.Test, T.Contains (K.full D).subtype
        (Hecke.convolutionIntegral Measure.haar h.val
          (Hecke.convolutionIntegral Measure.haar g.val k.val))

end Langlands.Stabilization.Spectral
