import Langlands.GroupScheme.SchemeActionStabilizer
import Langlands.GroupScheme.SchemeActionDominantOrbit
import Langlands.GroupScheme.Reductive.Semisimple
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.SubgroupBaseChange

/-! # The centre map to stabilizers and their fibres -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

open Descent

variable {S : Scheme.{u}} {G Z : GroupScheme S} {X T : Over S}
  (b : SchemeAction G X) (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z)
  (hb : center G ≤ b.kernel)

/-- The universal stabilizer represents the functor of points fixing the tautological point. -/
theorem stabilizerHom_represents : (stabilizerFunctor b).IsRepresentedBy (stabilizerHom b) :=
  (stabilizerFunctor b).isRepresentedBy_representingHom (stabIncl b) (mem_stabilizerFunctor_iff b)

include hz hb in
/-- The pullback of the centre fixes the tautological point. -/
theorem centerRange_le_stabilizer :
    SubgroupFunctor.range ((GroupScheme.baseChange X.hom).map z) ≤ stabilizerFunctor b := by
  rw [SubgroupFunctor.range_baseChangeHom, hz.2]
  intro U g hg
  exact b.act_eq_of_mem_kernel (hb _ hg) (basePoint U)

/-- The map from the centre over the acted-on scheme into the universal stabilizer. -/
def centerToStabilizer : (GroupScheme.baseChange X.hom).obj Z ⟶ stabilizerGroup b :=
  (stabilizerHom_represents b).factorHom _ (centerRange_le_stabilizer b z hz hb)

/-- The centre map over the parameter scheme of any family of points. -/
def centerToFibre (x : T ⟶ X) (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z)
    (hb : center G ≤ b.kernel) :
    (GroupScheme.baseChange T.hom).obj Z ⟶ (GroupScheme.baseChange x.left).obj (stabilizerGroup b) :=
  (pullbackComparison X.hom x.left T.hom x.w Z).inv ≫
    (GroupScheme.baseChange x.left).map (centerToStabilizer b z hz hb)

/-- Factorization of the centre, uniqueness on each family and naturality under every
change of parameter scheme, using the comparison from iterated to direct pullback. -/
def StabilizerCenterStatement : Prop :=
  ∀ {S : Scheme.{u}} {G Z : GroupScheme S} {X : Over S}
    (b : SchemeAction G X) (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z)
    (hb : center G ≤ b.kernel),
    centerToStabilizer b z hz hb ≫ stabilizerHom b = (GroupScheme.baseChange X.hom).map z ∧
    ∀ {T : Over S} (x : T ⟶ X),
      (∀ f : (GroupScheme.baseChange T.hom).obj Z ⟶
          (GroupScheme.baseChange x.left).obj (stabilizerGroup b),
        f ≫ fibreHom b x.left x.w = (GroupScheme.baseChange T.hom).map z ↔
          f = centerToFibre b x z hz hb) ∧
      ∀ {U : Over S} (a : U ⟶ T),
        (GroupScheme.baseChange a.left).map (centerToFibre b x z hz hb) ≫
          (pullbackComparison x.left a.left (a ≫ x).left rfl (stabilizerGroup b)).hom =
        (pullbackComparison T.hom a.left U.hom a.w Z).hom ≫ centerToFibre b (a ≫ x) z hz hb

end Langlands.GroupScheme.ActionStabilizer
