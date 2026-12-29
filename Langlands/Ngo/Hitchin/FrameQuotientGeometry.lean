import Langlands.Ngo.Hitchin.FrameQuotientStack
import Langlands.Ngo.Hitchin.FramePresentation
import Langlands.GroupScheme.FieldSeparatedProof
import Langlands.GroupScheme.TorsorQuotientAlgebraicProof
import Langlands.CategoryTheory.Sites.PseudofunctorPresheafHomTransport
import Langlands.AlgebraicGeometry.Stacks.TopologicalSpace

/-! # Diagonal and algebraicity of the Picard stack from frames -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks
open Langlands.CategoryTheory.PseudofunctorPresheafHomTransport

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) [Smooth J.X.hom] [IsAffineHom J.X.hom]

local notation "M" => markedGroup X J p x
local notation "P" => parameterStack X J p

/-- On all tests, isomorphisms of two Picard objects coincide with
isomorphisms of their labelled torsors of frames. -/
def frameDiagonalIso {T : Over (Spec (.of Ω))} (L N : (P).obj (.mk (op T))) :
    diagonalFiber (P) L N ≅ diagonalFiber E.frameQuotientStack
      ((E.toFrameQuotientStack.app (.mk (op T))).toFunctor.obj L)
      ((E.toFrameQuotientStack.app (.mk (op T))).toFunctor.obj N) := by
  refine Functor.isoWhiskerLeft T.iteratedSliceBackward.op
    (presheafHomIso E.toFrameQuotientStack L N ?_)
  intro Z
  have := E.toFrameQuotientStack_isEquivalence Z
  exact Functor.FullyFaithful.ofFullyFaithful _

theorem frameQuotientStack_affineDiagonal : HasAffineDiagonal E.frameQuotientStack := by
  let := E.framingAction
  have h : IsAffineHom (centralizer X J p).X.hom :=
    MorphismProperty.pullback_snd («P» := @IsAffineHom) J.X.hom p.left ‹IsAffineHom J.X.hom›
  have : IsAffineHom (M).toGrp.X.hom :=
    MorphismProperty.pullback_snd («P» := @IsAffineHom) (centralizer X J p).X.hom (mark X x) h
  have : IsSeparated E.group.X.hom := fieldSeparated Ω E.group.toGrp
  exact quotientAffineDiagonalStatement (M).toGrp E.group.X

private lemma affineDiagonal_of_iso {B : Scheme.{u}}
    {F G : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}} (α : Pseudofunctor.StrongTrans F G)
    (e : ∀ {T : Over B} (L N : F.obj (.mk (op T))),
      diagonalFiber F L N ≅ diagonalFiber G ((α.app (.mk (op T))).toFunctor.obj L)
        ((α.app (.mk (op T))).toFunctor.obj N))
    (h : HasAffineDiagonal G) : HasAffineDiagonal F := by
  intro T L N
  obtain ⟨I, ⟨i⟩, ha⟩ := h T
    ((α.app (.mk (op T))).toFunctor.obj L) ((α.app (.mk (op T))).toFunctor.obj N)
  exact ⟨I, ⟨i ≪≫ (e L N).symm⟩, ha⟩

include E in
theorem parameterAffineDiagonal : HasAffineDiagonal (P) :=
  affineDiagonal_of_iso E.toFrameQuotientStack E.frameDiagonalIso E.frameQuotientStack_affineDiagonal

include E in
/-- The universal framed family presents an Artin stack with affine diagonal. -/
theorem parameterArtinStack : IsArtinStack (P) := by
  have h : IsGroupoidStack (P) :=
    ⟨fun T => FppfTorsor.classifying_isGroupoid J.toGrp
      (.mk (op ((parameterTests X p).obj T))), parameterStack_isStack X J p⟩
  exact h.isArtinStack E.parameterAffineDiagonal.hasSchemeDiagonal
    E.parameterAtlas.hasSmoothSchemeAtlas

/-- The comparison induces a homeomorphism of the underlying spaces of stacks. -/
theorem frameQuotientStack_homeomorph : IsHomeomorph (pointsMap E.toFrameQuotientStack) :=
  isHomeomorph_pointsMap_of_equivalence E.toFrameQuotientStack E.toFrameQuotientStack_isEquivalence

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
