import Langlands.Stabilization.Geometric.Descent.MapUnipotentOrbit
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Localization of a full centralizer in geometric descent -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

universe u

namespace Langlands.Stabilization.Geometric

open Descent

set_option backward.isDefEq.respectTransparency false

theorem Descent.represents_precomp_iso {S : Scheme.{u}} {G H H' : GroupScheme S}
    {P : SubgroupFunctor G} {j : H ⟶ G} (hj : P.IsRepresentedBy j) (e : H' ≅ H) :
    P.IsRepresentedBy (e.hom ≫ j) := by
  refine ⟨?_, (SubgroupFunctor.range_iso_comp e j).trans hj.2⟩
  have : Mono j.hom.hom := hj.1
  have : IsIso e.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso e).hom)
  change Mono (e.hom.hom.hom ≫ j.hom.hom)
  infer_instance

namespace ComponentLocalization

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    {C : Component F} {D : Component K} (l : ComponentLocalization C D)
    {M : GroupScheme (Spec (CommRingCat.of F))} (x : C.points) {j : M ⟶ C.G}
    (hj : (C.G.pointCentralizer x).IsRepresentedBy j)

/-- Localize a homomorphism with target the global component. -/
def extendHom (j : M ⟶ C.G) : (GroupScheme.baseChange (algebraBaseMap F K)).obj M ⟶ D.G :=
  (GroupScheme.baseChange (algebraBaseMap F K)).map j ≫ l.iso.hom

include hj in
theorem centralizer_represents :
    (D.G.pointCentralizer (l.onPoints x)).IsRepresentedBy (l.extendHom j) := by
  have hb := hj.baseChange (algebraBaseMap F K)
  rw [pointCentralizer_baseChange] at hb
  unfold onPoints
  rw [MonoidHom.comp_apply, rationalExtend_eq_baseChangeSectionHom]
  exact isRepresentedBy_pointCentralizer_comp_iso hb l.iso

include hj in
theorem centralizer_reductive (hM : IsConnectedReductive M) :
    IsConnectedReductive (fullCentralizer D.reductive (l.onPoints x)).group :=
  ConnectedCentralizer.reductive D.reductive (l.onPoints x) (l.centralizer_represents x hj)
    (connectedReductiveFieldExtensionStatement F K M hM)

/-- The localized homomorphism from a component presenting the centralizer
represents the full preimage used for descent with trivial quotient. -/
theorem represents_descendant {B : Component F} {E : Component K}
    (m : ComponentLocalization B E) {f : B.G ⟶ C.G}
    (hf : (C.G.pointCentralizer x).IsRepresentedBy f) :
    (SubgroupFunctor.range (descendantι D.reductive (l.onPoints x) (𝟙 D.G))).IsRepresentedBy
      (m.mapHom l f) := by
  rw [(ConnectedCentralizer.descendant_represents D.reductive (l.onPoints x)
    (l.centralizer_reductive x hf B.reductive)).2]
  exact represents_precomp_iso (l.centralizer_represents x hf) m.iso.symm

end ComponentLocalization

end Langlands.Stabilization.Geometric
