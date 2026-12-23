import Langlands.Ngo.Hitchin.NormalizedPicard

/-! # A representability premise for unframed classes on a geometric curve -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false

namespace Langlands.Ngo.Hitchin

/-- A natural injection from the groups of sections over test families
to the functor of points of a finite étale group. -/
def SectionsEmbedInFiniteEtale {k : Type u} [Field k] (Y : Over (Spec (.of k)))
    (J : CommGroupScheme Y.left) : Prop :=
  ∃ (F : CommGroupScheme (Spec (.of k)))
    (e : ∀ T : Over (Spec (.of k)), (family Y T ⟶ J.X) →* (T ⟶ F.X)),
    IsFinite F.X.hom ∧ Etale F.X.hom ∧ (∀ T, Function.Injective (e T)) ∧
    ∀ {S T : Over (Spec (.of k))} (f : S ⟶ T) (a : family Y T ⟶ J.X),
      e S ((Over.pullback Y.hom).map f ≫ a) = f ≫ e T a

/-- Representability of the fppf sheaf of classes of bundles for a smooth
affine commutative group with the indicated bound on its global sections.
This premise concerns the existence and group law of a smooth model only. -/
def UnframedPicardPremise : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    (J : CommGroupScheme Y.left) [IsAffineHom J.X.hom] [Smooth J.X.hom],
    SectionsEmbedInFiniteEtale Y J → Nonempty (UnframedPicardRepresentation Y J)

/-- A comparison that is invertible on a nonempty open of the geometric
curve supplies the section bound from finite étale sections of the target. -/
def UnframedPicardOfComparisonStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    (J : CommGroupScheme Y.left) [IsAffineHom J.X.hom] [Smooth J.X.hom]
    {K : CommGroupScheme Y.left} (j : J ⟶ K) (V : Y.left.Opens),
    (V : Set Y.left).Nonempty → IsIso ((CommGroupScheme.baseChange V.ι).map j) →
    FiniteEtaleSections Y K →
      SectionsEmbedInFiniteEtale Y J ∧
      (UnframedPicardPremise.{u} → Nonempty (UnframedPicardRepresentation Y J))

end Langlands.Ngo.Hitchin
