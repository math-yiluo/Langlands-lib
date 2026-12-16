import Langlands.GroupScheme.RelativeIdentityComponentStatements
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Separatedness of smooth groups with geometrically connected fibres -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A smooth group scheme with geometrically connected fibres is separated over its base. -/
def SmoothConnectedSeparatedStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S), Smooth G.X.hom →
    GeometricallyConnected G.X.hom → IsSeparated G.X.hom

end Langlands.GroupScheme
