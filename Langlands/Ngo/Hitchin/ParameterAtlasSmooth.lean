import Langlands.Ngo.Hitchin.FamilyPoints
import Langlands.Ngo.Hitchin.ParameterStack
import Langlands.AlgebraicGeometry.Stacks.CoarseSpace

/-! # Infinitesimal lifting and smooth charts for families of torsors on a curve -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Stacks

namespace Langlands.Ngo.Hitchin

/-- For a smooth open subgroup of an affine group, classes of torsors lift over
square-zero affine thickenings of parameter tests. Locally finitely presented
charts of family atlases for these classes are smooth. -/
def ParameterAtlasSmoothStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    {A : Over (Spec (.of k))} {C : Over X.left}
    (J : CommGroupScheme C.left) [Smooth J.X.hom]
    (M : CommGroupScheme C.left) (emb : J ⟶ M)
    [IsOpenImmersion (CommGroupScheme.groupHom emb).hom.hom.left]
    [IsAffineHom M.X.hom] (a : Parameter X C A),
    let F := isoClasses (parameterStack X J a)
    (∀ (R : CommRingCat.{u}) (I : Ideal R), I ^ 2 = ⊥ → ∀ (b : Spec R ⟶ A.left),
      let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      let q : Over.mk (i ≫ b) ⟶ Over.mk b := Over.homMk i rfl
      Function.Surjective (F.map q.op)) ∧
    (∀ (D : FamilyAtlas F) [LocallyOfFinitePresentation D.chart.hom], Smooth D.chart.hom)

end Langlands.Ngo.Hitchin
