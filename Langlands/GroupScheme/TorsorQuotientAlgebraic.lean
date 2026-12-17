import Langlands.GroupScheme.TorsorQuotientChart
import Langlands.AlgebraicGeometry.Stacks.AlgebraicStack
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # The diagonal and presentations of an action quotient -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.Stacks

variable {S : Scheme.{u}}

/-- All pullbacks of the diagonal along pairs of objects are affine schemes
relative to the corresponding test scheme. -/
def HasAffineDiagonal (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}) : Prop :=
  ∀ (T : Over S) (x y : F.obj (.mk (op T))), ∃ I : Over T.left,
    Nonempty ((AlgebraicSpace.schemeYoneda T.left).obj I ≅ diagonalFiber F x y) ∧
    IsAffineHom I.hom

lemma HasAffineDiagonal.hasSchemeDiagonal
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}} (h : HasAffineDiagonal F) :
    HasSchemeDiagonal F := by
  intro T x y
  obtain ⟨I, e, _⟩ := h T x y
  exact ⟨I, e⟩

end Langlands.AlgebraicGeometry.Stacks

namespace Langlands.GroupScheme.FppfTorsor

/-- Affine diagonal of the quotient by an affine group on a separated scheme. -/
def QuotientAffineDiagonalStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) [IsAffineHom G.X.hom] (Z : Over S)
    [ModObj G.X Z] [IsSeparated Z.hom], HasAffineDiagonal (QuotientObject.quotient G Z)

variable {S : Scheme.{u}} {G : GroupScheme S}

/-- An fpqc local property of an affine group passes to every torsor. -/
lemma property_of_group [IsAffineHom G.X.hom] (P : FppfTorsor G)
    (M : MorphismProperty Scheme.{u}) [M.IsStableUnderBaseChange] [M.RespectsIso]
    [M.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (hG : M G.X.hom) : M P.X.hom := by
  have := P.affine
  have : IsIso (ModObj.leftSMul G.X P.X).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (ModObj.leftSMul G.X P.X)))
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := M)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := P.X.hom)
    ⟨⟨P.surjective, P.flat⟩, inferInstance⟩
  apply (M.cancel_left_of_respectsIso (ModObj.leftSMul G.X P.X).left _).mp
  have he : (ModObj.leftSMul G.X P.X).left ≫ Limits.pullback.snd P.X.hom P.X.hom =
      Limits.pullback.snd G.X.hom P.X.hom :=
    congrArg CommaMorphism.left (ModObj.leftSMul_snd (M := G.X) (X := P.X))
  rw [he]
  exact M.pullback_snd _ _ hG

namespace QuotientObject

variable (G : GroupScheme S) [IsAffineHom G.X.hom] (Z : Over S) [ModObj G.X Z]

/-- Test the tautological chart using the structural property of the group. -/
lemma chart_isPresentation [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (hc : QuotientChartStatement.{u}) (M : MorphismProperty Scheme.{u})
    [M.IsStableUnderBaseChange] [M.RespectsIso]
    [M.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (hG : M G.X.hom) :
    IsPresentation (quotient G Z) M (chart G Z) := by
  intro T Q
  change Fiber G Z T at Q
  let := TwistBaseChange.action T.hom G Z
  have : IsAffineHom ((baseChange T.hom).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom T.hom inferInstance
  exact ⟨(AlgebraicSpace.schemeToSpace T.left).obj Q.P.X, hc G Z T Q,
    AlgebraicSpace.HasAtlasProperty.of_scheme Q.P.X
      ⟨Q.P.property_of_group M (M.pullback_snd G.X.hom T.hom hG), Q.P.surjective⟩⟩

lemma groupoidStack (hs : QuotientStackStatement.{u}) : IsGroupoidStack (quotient G Z) :=
  ⟨fun _ => inferInstance, hs G Z⟩

variable [IsSeparated Z.hom]

lemma isArtinStack [Smooth G.X.hom] (hs : QuotientStackStatement.{u})
    (hd : QuotientAffineDiagonalStatement.{u}) (hc : QuotientChartStatement.{u}) :
    IsArtinStack (quotient G Z) :=
  ⟨groupoidStack G Z hs, (hd G Z).hasSchemeDiagonal.hasSpaceDiagonal,
    Z, chart G Z, chart_isPresentation G Z hc (@Smooth) inferInstance⟩

lemma isDeligneMumford [Etale G.X.hom] (hs : QuotientStackStatement.{u})
    (hd : QuotientAffineDiagonalStatement.{u}) (hc : QuotientChartStatement.{u}) :
    IsDeligneMumford (quotient G Z) :=
  ⟨groupoidStack G Z hs, (hd G Z).hasSchemeDiagonal.hasSpaceDiagonal,
    Z, chart G Z, chart_isPresentation G Z hc (@Etale) inferInstance⟩

end QuotientObject

end Langlands.GroupScheme.FppfTorsor
