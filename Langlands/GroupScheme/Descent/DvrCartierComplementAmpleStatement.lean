import Langlands.AbelianScheme.GroupScheme
import Langlands.AlgebraicGeometry.FibreDenseOpenPullback
import Langlands.AlgebraicGeometry.Picard.Ample
import Langlands.AlgebraicGeometry.Picard.RelativeEffectiveDivisor
import Langlands.CommutativeAlgebra.StrictHenselianDvrExtensionStatement
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Ampleness of Cartier complements in smooth groups over strictly Henselian DVRs -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard

namespace Langlands.GroupScheme.Descent

/-- In a smooth separated group scheme of finite type over a strictly Henselian DVR,
the line bundle of an effective Cartier divisor complementary to a fibre-dense
affine open is ample. -/
def DvrCartierComplementAmpleStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (G : GroupScheme (Spec (CommRingCat.of R))),
    Smooth G.X.hom → IsSeparated G.X.hom → QuasiCompact G.X.hom →
    ∀ (U : G.X.left.Opens) (D : EffectiveCartierDivisor G.X.left),
      IsAffineOpen U → FibreGenerizationDense G.X.hom (U : Set G.X.left) →
      (D.ideal.support : Set G.X.left) = (U : Set G.X.left)ᶜ →
      D.lineBundle.IsAmple

end Langlands.GroupScheme.Descent
