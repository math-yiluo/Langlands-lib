import Langlands.Geometry.EtaleDerivedSections
import WeilConjectures.AlgebraicGeometry.Sites.Kummer

/-!
# Comparison of module and abelian étale cohomology

The Stacks Project, Cohomology on Sites, Lemma 21.12.4 (Tag 03FD) compares
module and abelian sheaf cohomology on a site. Here the site is the small
étale site of a quasi-compact quasi-separated scheme, with a constant
coefficient ring and a universe lift on the underlying abelian sheaf.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Geometry

universe u

set_option autoImplicit false

namespace Langlands.Cohomology

/-- For a sheaf of `R`-modules on the small étale site of a quasi-compact
quasi-separated scheme, its module-valued derived global sections agree in
each degree as an abelian group with `Sheaf.H` of an abelian sheaf whose
presheaf is isomorphic to the underlying presheaf after lifting its values
from `Type u` to `Type (u + 1)`. -/
def EtaleModuleAbelianCohomologyStatement (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (R : Type u) [CommRing R] : Prop :=
  ∀ (T : EtaleDerivedSections.ModuleSheaf X R)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
    Nonempty (G.obj ≅ T.obj ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u}) →
    ∀ q : ℕ, Nonempty ((EtaleDerivedSections.cohomology X R q).obj T ≃+ Sheaf.H G q)

end Langlands.Cohomology
