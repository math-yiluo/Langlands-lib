import Langlands.Ngo.Hitchin.PicardAtlasComponents
import Langlands.Ngo.Hitchin.BunStack

/-! # Local bundle charts for the component sheaf -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.EtaleFamilyComponents Langlands.AlgebraicGeometry.Stacks

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- Étale locally on the parameter space, a locally finitely presented family
atlas of bundle classes on the product curve suffices for open component equality. -/
def LocalPicardAtlasStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    {A : Over (Spec (.of k))} {C : Over X.left}
    (J : CommGroupScheme C.left) [Smooth J.X.hom]
    (M : CommGroupScheme C.left) (emb : J ⟶ M)
    [IsOpenImmersion (CommGroupScheme.groupHom emb).hom.hom.left]
    [IsAffineHom M.X.hom] (a : Parameter X C A) (h : GeometricCentralizersAffine X J a),
    (∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ A) [Etale f.left],
      let c := (Over.pullback X.hom).map f ≫ a
      ∃ D : FamilyAtlas (isoClasses (bunStack (Over.mk (projection X S)) (centralizer X J c).toGrp)),
        LocallyOfFinitePresentation D.chart.hom) →
    OpenEquality (picardFamilies X J a h)

end Langlands.Ngo.Hitchin
