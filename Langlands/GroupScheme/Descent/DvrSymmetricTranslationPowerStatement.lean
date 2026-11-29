import Langlands.AbelianScheme.GroupScheme
import Langlands.AlgebraicGeometry.Picard.LineBundlePullback
import Langlands.AlgebraicGeometry.Modules.SectionPowers
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.CommutativeAlgebra.StrictHenselianDvrExtensionStatement
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Symmetric translation powers of line bundles over a strictly Henselian DVR -/

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.PointTopology
open Langlands.SchemeModule Langlands.Scheme.Modules

namespace Langlands.GroupScheme.Descent

/-- A section in the fibrewise identity component gives inverse translations whose
pullbacks of a suitable tensor power multiply to the doubled tensor power. -/
def DvrSymmetricTranslationPowerStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (G : GroupScheme (Spec (CommRingCat.of R))) [Smooth G.X.hom]
    [IsSeparated G.X.hom] [QuasiCompact G.X.hom]
    (V : G.X.left.Opens), GeometricallyIntegral (V.ι ≫ G.X.hom) →
    Set.range η[G.X].left ⊆ V →
    ∀ (a : RationalPoint R G.X), Set.range a.left ⊆ V →
    ∀ (L : LineBundle G.X.left), ∃ n : ℕ, 0 < n ∧
      Nonempty (tensorObj
        (tensorPow ((LineBundle.pullback (GrpObj.mulRight a).hom.left).obj L).obj n)
        (tensorPow ((LineBundle.pullback (GrpObj.mulRight a).inv.left).obj L).obj n) ≅
        tensorPow L.obj (n + n))

end Langlands.GroupScheme.Descent
