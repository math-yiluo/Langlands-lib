import Langlands.Ngo.Hitchin.FrameOrbitCover
import Langlands.Ngo.Hitchin.TorusChartBaseChangeProof
import Langlands.GroupScheme.TorsorQuotientAlgebraicProof
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent

/-! # Proper target maps for torsors acting through translations -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {S T : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]

/-- A map to a group under which the action becomes translation through a proper shift. -/
structure ProperShift (G : GroupScheme S) (Z : Over S) [ModObj G.X Z] (H : GroupScheme S) where
  shift : G.X ⟶ H.X
  proj : Z ⟶ H.X
  proper : IsProper shift.left
  translate : ∀ {U : Over S} (g : U ⟶ G.X) (z : U ⟶ Z),
    (g • z) ≫ proj = (g ≫ shift) * (z ≫ proj)

namespace ProperShift

open private Langlands.Ngo.Hitchin.Framing.fst_pullback from Langlands.Ngo.Hitchin.FrameOrbitCover
open TwistBaseChange
variable (D : ProperShift G Z H)

/-- The translation equation and properness persist over every test scheme. -/
def pull (b : T ⟶ S) :
    letI := action b G Z
    ProperShift ((baseChange b).obj G) ((Over.pullback b).obj Z) ((baseChange b).obj H) := by
  let := action b G Z
  refine ⟨(Over.pullback b).map D.shift, (Over.pullback b).map D.proj,
    MorphismProperty.of_isPullback (P := @IsProper)
      (TorusChartBaseChangeProof.isPullback_pullback_map b D.shift) D.proper, ?_⟩
  intro U g z
  apply (point b H.X U).injective
  erw [point_map b D.proj, point_smul b G Z, D.translate, ← point_map b D.shift,
    ← point_map b D.proj]
  exact (point_binary b μ[H.X] _ _).symm

private def translation {V : Over S} (b : V ⟶ H.X) : H.X ⊗ V ≅ H.X ⊗ V where
  hom := lift (fst _ _ * (snd _ _ ≫ b)) (snd _ _)
  inv := lift (fst _ _ / (snd _ _ ≫ b)) (snd _ _)
  hom_inv_id := by
    simp only [comp_lift, GrpObj.comp_div, lift_fst, lift_snd_assoc, lift_snd,
      mul_div_cancel_right, lift_fst_snd]
  inv_hom_id := by
    simp only [comp_lift, MonObj.comp_mul, lift_fst, lift_snd_assoc, lift_snd,
      div_mul_cancel, lift_fst_snd]

variable (Q : QuotientObject G Z)

private theorem trivialization :
    ModObj.leftSMul G.X Q.P.X ≫ ((Q.a.hom ≫ D.proj) ⊗ₘ 𝟙 Q.P.X) =
      (D.shift ⊗ₘ 𝟙 Q.P.X) ≫ (translation (H := H) (Q.a.hom ≫ D.proj)).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [translation, Category.assoc, tensorHom_fst, ModObj.leftSMul_fst_assoc,
      lift_fst, MonObj.comp_mul, tensorHom_snd_assoc, Category.id_comp]
    have hg : fst G.X Q.P.X • snd G.X Q.P.X = γ[G.X, Q.P.X] := by
      change lift _ _ ≫ γ[G.X, Q.P.X] = _
      rw [lift_fst_snd, Category.id_comp]
    rw [← hg, ← Category.assoc, Q.a.equivariant, D.translate, Category.assoc]
  · simp only [translation, Category.assoc, tensorHom_snd, lift_snd, Category.comp_id,
      ModObj.leftSMul_snd]

variable [IsAffineHom G.X.hom]

theorem proper_projection : IsProper (Q.a.hom ≫ D.proj).left := by
  let b := Q.a.hom ≫ D.proj
  have : IsAffineHom Q.P.X.hom := Q.P.affine
  have hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) Q.P.X.hom :=
    ⟨⟨Q.P.surjective, Q.P.flat⟩, inferInstance⟩
  have h := (Langlands.Ngo.Hitchin.Framing.fst_pullback b Q.P.X).map (Over.forget S)
  apply MorphismProperty.of_isPullback_of_descendsAlong (P := @IsProper)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h.flip
    (MorphismProperty.pullback_fst (P := @Surjective ⊓ @Flat ⊓ @QuasiCompact) H.X.hom _ hp)
  have : IsIso (ModObj.leftSMul G.X Q.P.X).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (ModObj.leftSMul G.X Q.P.X)))
  change IsProper (b ⊗ₘ 𝟙 Q.P.X).left
  apply (MorphismProperty.cancel_left_of_respectsIso (@IsProper)
    (ModObj.leftSMul G.X Q.P.X).left _).mp
  rw [← Over.comp_left, D.trivialization Q, Over.comp_left]
  have : IsProper (D.shift ⊗ₘ 𝟙 Q.P.X).left := MorphismProperty.of_isPullback (P := @IsProper)
    ((Langlands.Ngo.Hitchin.Framing.fst_pullback D.shift Q.P.X).map (Over.forget S)) D.proper
  have : IsIso (translation (H := H) b).hom.left :=
    inferInstanceAs (IsIso ((Over.forget S).map (translation (H := H) b).hom))
  infer_instance

include D in
/-- The equivariant map from the torsor to the acted-on scheme is proper. -/
theorem proper_target [IsSeparated Z.hom] : IsProper Q.a.hom.left := by
  have h : IsProper (Q.a.hom.left ≫ D.proj.left) := D.proper_projection Q
  have : IsSeparated (D.proj.left ≫ H.X.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated D.proj.left := IsSeparated.of_comp _ H.X.hom
  exact IsProper.of_comp _ D.proj.left

open Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace (schemeYoneda)
open Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentation (localRepresentativeIso)
open QuotientObject.Descent (Obj data)
open QuotientObject.Diagonal (affine_torsor model localModel)

include D in
/-- The scheme of isomorphisms between two quotient objects is proper
over the test scheme. -/
theorem proper_diagonal [IsSeparated Z.hom] {X : Over S} (A B : Obj G Z X)
    (W : Over X.left)
    (e : (schemeYoneda X.left).obj W ≅ diagonalFiber (QuotientObject.quotient G Z) A B) :
    IsProper W.hom := by
  let := action X.hom G Z
  have : IsAffineHom ((baseChange X.hom).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom X.hom inferInstance
  have : IsSeparated ((Over.pullback X.hom).obj Z).hom :=
    MorphismProperty.pullback_snd (P := @IsSeparated) Z.hom X.hom inferInstance
  have hb : IsProper (data B).a.hom.left := (D.pull X.hom).proper_target (data B)
  let P := (data A).P
  have : IsAffineHom P.X.hom := affine_torsor A
  let p : Over.mk P.X.hom ⟶ P.X := 𝟙 P.X
  let M := model (A := A) P.X.hom p B
  have hm : IsProper M.hom := MorphismProperty.pullback_snd (P := @IsProper)
    _ (p.left ≫ (data A).a.hom.left) hb
  let d := (Functor.RepresentableBy.equivUliftYonedaIso.{u+1} _ M)
    (localModel (A := A) P.X.hom p B)
  let i := localRepresentativeIso P.X.hom W e M d
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsProper)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := P.X.hom)
    ⟨⟨P.surjective, P.flat⟩, inferInstance⟩
  change IsProper ((Over.pullback P.X.hom).obj W).hom
  rw [← Over.w i.hom]
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsProper) i.hom.left M.hom).mpr hm

end ProperShift
end Langlands.Ngo.Hitchin
