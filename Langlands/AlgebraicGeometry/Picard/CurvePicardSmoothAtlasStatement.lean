import Langlands.AlgebraicGeometry.Picard.RelativeAutomorphisms
import Langlands.AlgebraicGeometry.Picard.StackAtlas
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.KrullDimension
import WeilConjectures.AlgebraicGeometry.Picard.Defs

/-! # Smoothness of the relative Picard sheaf of a proper family of curves -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

open AlgebraicSpace

/-- For a proper family with fibres of dimension at most one over a locally noetherian
base, a locally finite type smooth scheme atlas of the Picard stack and smooth relative
automorphism schemes imply that the fppf Picard sheaf has an étale surjective scheme atlas
smooth over the base. -/
def CurvePicardSmoothAtlasStatement : Prop :=
  ∀ (S X : Scheme.{u}) (f : X ⟶ S),
    IsLocallyNoetherian S → IsProper f →
    (∀ (k : Type u) [Field k] (t : Spec (.of k) ⟶ S),
      topologicalKrullDim (pullback t f : Scheme.{u}) ≤ 1) →
    PicardGroupoid.HasLocallyFiniteTypeSmoothSchemeAtlas f →
    PicardGroupoid.HasSmoothRelativeAutomorphismSchemes f →
      ∃ (U : Over S) (a : (schemeYoneda S).obj U ⟶ (picardFunctor f).obj),
        IsEtale a ∧ IsSurjective a ∧ Smooth U.hom

end Langlands.AlgebraicGeometry.Picard
