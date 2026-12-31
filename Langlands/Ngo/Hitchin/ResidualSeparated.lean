import Langlands.Ngo.Hitchin.QuotientProperShift
import Langlands.Ngo.Hitchin.ResidualProduct
import Langlands.AlgebraicGeometry.Stacks.Proper
import Langlands.AlgebraicGeometry.AlgebraicSpace.UniversallyClosedSourceCover
import Langlands.AlgebraicGeometry.AlgebraicSpace.BaseCompositionDiagonal
import Langlands.AlgebraicGeometry.AlgebraicSpace.ExtensionProduct
import Langlands.AlgebraicGeometry.AlgebraicSpace.AtlasIsoTransport
import Langlands.AlgebraicGeometry.AlgebraicSpace.RelativeHelpers

/-! # Separatedness of the residual quotient -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

private lemma schemeIdentity (U : Over S) :
    IsEtale (𝟙 ((schemeYoneda S).obj U)) ∧ IsSurjective (𝟙 ((schemeYoneda S).obj U)) := by
  constructor
  · simpa using isEtale_map (𝟙 U) (by change Etale (𝟙 U.left); infer_instance)
  · change (MorphismProperty.inverseImage (@Surjective.{u}) (Over.forget S)).relative
      (schemeYoneda S) (𝟙 ((schemeYoneda S).obj U))
    have : (MorphismProperty.inverseImage (@Surjective.{u})
        (Over.forget S)).IsStableUnderBaseChange := isStableUnderBaseChange_inverseImage_forget
    simpa using (MorphismProperty.relative_map
      (P := MorphismProperty.inverseImage (@Surjective.{u}) (Over.forget S))
      (F := schemeYoneda S) (f := 𝟙 U) (by change Surjective (𝟙 U.left); infer_instance))

/-- Properness of a scheme over the base implies properness of the
structural morphism of the associated algebraic space. -/
theorem structural_proper_of_scheme (U : Over S) [IsProper U.hom] :
    IsProperMorphism (structuralMorphism ((schemeToSpace S).obj U)) := by
  let X := (schemeToSpace S).obj U
  let V : Over S := Over.mk (𝟙 S)
  let q : U ⟶ V := Over.homMk U.hom (by simp [V])
  have he : structuralMorphism X = (schemeToSpace S).map q := by
    apply (homEquiv _ _).injective
    exact (basePresheafIsTerminal S).hom_ext _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · let P := (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsClosedImmersion.{u})
      (Over.forget S)).relative (schemeYoneda S)
    have hd : P (diag X.presheaf) := isClosedImmersion_diag_schemeYoneda U
    rw [BaseComposition.diag_iff_diagonal_terminal P] at hd
    exact (MorphismProperty.arrow_mk_iso_iff P.diagonal
      (Arrow.isoMk' (hom (structuralMorphism X)) (terminal.from X.presheaf) (Iso.refl _)
        ((basePresheafIsTerminal S).uniqueUpToIso terminalIsTerminal)
        (terminalIsTerminal.hom_ext _ _))).mpr hd
  · rw [he]
    intro T hT y
    have : (MorphismProperty.inverseImage (@QuasiCompact.{u})
        (Over.forget S)).IsStableUnderBaseChange := isStableUnderBaseChange_inverseImage_forget
    have h := MorphismProperty.relative_map
      (P := MorphismProperty.inverseImage (@QuasiCompact.{u}) (Over.forget S))
      (F := schemeYoneda S) (f := q) (show QuasiCompact U.hom by infer_instance)
    let r := h.1
    have : QuasiCompact (r.snd y).left := h.2 y (r.fst y) (r.snd y) (r.isPullback y)
    let e := (r.isPullback y).isoPullback
    obtain ⟨h₁, h₂⟩ := schemeIdentity (r.pullback y)
    exact ⟨r.pullback y, 𝟙 _ ≫ e.hom, QuasiCompact.compactSpace_of_compactSpace (r.snd y).left,
      h₁.comp_iso e, h₂.comp_iso e⟩
  · refine ⟨U, V, 𝟙 _, 𝟙 _, q, (schemeIdentity U).1, (schemeIdentity U).2,
      (schemeIdentity V).1, show LocallyOfFiniteType U.hom by infer_instance, ?_⟩
    exact (basePresheafIsTerminal S).hom_ext _ _
  · rw [he]
    exact isUniversallyClosedMorphism_schemeToSpace q (show UniversallyClosed U.hom by infer_instance)

end Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

open Langlands.AlgebraicGeometry.AlgebraicSpace (schemeToSpace structural_proper_of_scheme)
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]

/-- A proper shift gives a separated quotient. -/
theorem ProperShift.separated (D : ProperShift G Z H) [IsAffineHom G.X.hom] [IsSeparated Z.hom] :
    IsSeparatedStack (QuotientObject.quotient G Z) := by
  intro T A B
  obtain ⟨W, ⟨e⟩, _⟩ := quotientAffineDiagonalStatement G Z T A B
  have : IsProper W.hom := D.proper_diagonal A B W e
  exact ⟨(schemeToSpace T.left).obj W, ⟨e⟩, structural_proper_of_scheme W⟩

namespace DiscProduct.ResidualProduct

open private operation operation_apply from Langlands.Ngo.Hitchin.ResidualProduct

variable (R : ResidualProduct S)

/-- Project the residual action to translation on the framed group. -/
def properShift (h : IsProper R.shift.left) :
    letI := R.action
    ProperShift R.group R.space R.framed.toGrp := by
  let := R.action
  refine ⟨R.shift, snd _ _, h, ?_⟩
  intro U k z
  change (lift k z ≫ operation R) ≫ snd _ _ = _
  rw [operation_apply, lift_snd]

variable [IsAffineHom R.localGroup.X.hom] [IsAffineHom R.frames.X.hom]
  [IsSeparated R.localSpace.hom] [IsSeparated R.framed.X.hom]

theorem separated (h : IsProper R.shift.left) : IsSeparatedStack R.quotient := by
  let := R.action
  exact (R.properShift h).separated

/-- A finite parameterization of the kernel of a map to a separated
group gives the required proper shift. -/
theorem separated_of_kernel {L : GroupScheme S} [IsSeparated L.X.hom]
    (f : R.framed.toGrp ⟶ L) (q : R.group.X ⟶ (GroupScheme.kernel f).X)
    (h : q ≫ (kernelι f).hom.hom = R.shift) [IsFinite q.left] : IsSeparatedStack R.quotient := by
  apply R.separated
  rw [← h, Over.comp_left]
  have : IsClosedImmersion (kernelι f).hom.hom.left := kernelι_isClosedImmersion f
  infer_instance

end DiscProduct.ResidualProduct
end Langlands.Ngo.Hitchin
