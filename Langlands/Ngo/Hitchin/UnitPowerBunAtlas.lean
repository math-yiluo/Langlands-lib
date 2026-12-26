import Langlands.Ngo.Hitchin.BunStack
import Langlands.Ngo.Hitchin.PicardAdditive
import Langlands.Ngo.Hitchin.UnitRestriction
import Langlands.AlgebraicGeometry.Stacks.SchemeAtlas
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Smooth charts for bundles under a power of the restriction of units -/

universe u v
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- Let `X` be proper over a field and `p : Z ⟶ X` finite, flat and locally of finite
presentation. If `J` represents the units on the cover and `K` is a finite power of `J`,
then the stack of `K`-bundles on `X` has a smooth surjective scheme atlas locally of finite
type over the field. -/
def UnitPowerBunAtlasStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k))) [IsProper X.hom]
    {Z : Scheme.{u}} (p : Z ⟶ X.left) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    {J K : CommGroupScheme X.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
    {I : Type v} [Fintype I], UnitRestriction p J → PowerCoordinates J K I →
      Langlands.AlgebraicGeometry.Stacks.HasLocallyFiniteTypeSmoothSchemeAtlas
        (bunStack X K.toGrp)

end Langlands.Ngo.Hitchin
