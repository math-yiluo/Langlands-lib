import Langlands.GroupScheme.Descent.Data
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Effective descent of smooth group schemes along field extensions -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Descent

/-- Let `K → K'` be an extension of fields in universe `u`. Every actual Čech descent datum,
along `Spec K' ⟶ Spec K`, on a smooth, separated `K'`-group scheme of finite type has a
solution: a `K`-group scheme whose base change is identified with the given group compatibly
with the datum. The descended group is smooth, separated and of finite type over `K`. -/
def FieldSmoothGroupSchemeDescentStatement : Prop :=
  ∀ (K K' : Type u) [Field K] [Field K'] [Algebra K K']
    (G : GroupScheme (Spec (CommRingCat.of K'))),
    Smooth G.X.hom → IsSeparated G.X.hom → LocallyOfFiniteType G.X.hom →
      QuasiCompact G.X.hom →
      ∀ D : Datum (Spec.map (CommRingCat.ofHom (algebraMap K K'))) G,
        ∃ s : Solution D, Smooth s.obj.X.hom ∧ IsSeparated s.obj.X.hom ∧
          LocallyOfFiniteType s.obj.X.hom ∧ QuasiCompact s.obj.X.hom

end Langlands.GroupScheme.Descent
