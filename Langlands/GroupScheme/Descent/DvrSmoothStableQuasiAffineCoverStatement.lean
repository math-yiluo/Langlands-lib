import Langlands.GroupScheme.Descent.DatumRelation
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Stable quasi-affine covers of smooth group schemes with descent data over a DVR extension -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Descent

/-- Let `R → R'` be a faithfully flat extension of discrete valuation rings in universe `u`, let
`G` be a smooth, separated `R'`-group scheme of finite type, and let `D` be an actual Čech
descent datum on `G` along `Spec R' ⟶ Spec R`. Every point of `G` lies in a quasi-affine open
subscheme `W` stable under the datum: the inverse images of `W` under the two endpoint maps
`D.source` and `D.target` of the relation scheme of `D` agree. -/
def DvrSmoothStableQuasiAffineCoverStatement : Prop :=
  ∀ (R R' : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [Module.FaithfullyFlat R R'] (G : GroupScheme (Spec (CommRingCat.of R'))),
    Smooth G.X.hom → IsSeparated G.X.hom → LocallyOfFiniteType G.X.hom →
      QuasiCompact G.X.hom →
      ∀ D : Datum (Spec.map (CommRingCat.ofHom (algebraMap R R'))) G,
        ∀ x : G.X.left, ∃ W : G.X.left.Opens, x ∈ W ∧
          D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W ∧ W.toScheme.IsQuasiAffine

end Langlands.GroupScheme.Descent
