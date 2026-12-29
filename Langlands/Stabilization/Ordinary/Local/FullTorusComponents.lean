import Langlands.Stabilization.Ordinary.Local.FullCompletion
import Langlands.Stabilization.Elliptic.AdelicTorusLocalCompatibility

/-! # Torus components and the degree of a full splitting extension -/

open AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open Langlands.Stabilization.Elliptic

namespace Langlands.Stabilization.Ordinary.Local

/-- The splitting degree kills all components. At a full finite place, restriction
on dual points induces an isomorphism on components, uniquely determined there. -/
def FullTorusComponentsStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp →
    (∀ c : Components (geometricAction F T), c ^ Module.finrank F E = 1) ∧
    ∀ P : FullCompletion F E,
      ∃! e : Components (geometricAction F T) ≃* LocalComponents F T (finiteDecomposition F P.v),
        ∀ κ : fixedDual (geometricAction F T),
          e (component (geometricAction F T) κ) = localComponent F T (finiteDecomposition F P.v) κ

end Langlands.Stabilization.Ordinary.Local
