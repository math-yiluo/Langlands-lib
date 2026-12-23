import Langlands.Ngo.Hitchin.DiscRestrictionPairs

/-! # Computing a component of indexed gluing on the curve -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc
open DiscFrames (torsorRestrictions pairRestrictions torsorComparison pairComparison)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  {G : GroupScheme (curve X R)} [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] {Z : Over (curve X R)} [ModObj G.X Z] [IsAffineHom Z.hom]

local notation "i₀" => intoAway X s hs δ R cartierDiagramStatement
local notation "j₀" => intoDiscs X R s δ
local notation "d₀" => discι X R s δ
local notation "k₀" => punctureι X R s δ
local notation "b₀" => punctureIn X R s δ
local notation "h₀" => puncture_square X R s δ
local notation "u₀" => away X R s hs
local notation "i₁" => punctureOpen X R s δ hs
local notation "e₀" => indexedTorsorGluing X R s δ hs G cartierDiagramStatement
local notation "e₁" => indexedPairGluing X R s δ hs G Z cartierDiagramStatement

/-- The indexed component of a framed global torsor is its direct restriction
with the restricted open frame. -/
def torsorDisc (Q : FppfTorsor G) {I : Fiber G u₀}
    (g : I ⟶ Q.pullback (u₀).hom) (x : s) :
    DiscFrames.onDisc e₀ Q g x ≅ DiscFrames.directTorsor (i₁ x) (b₀ x) Q g := by
  have h := (torsorRestrictions Q).split_transition i₀ j₀ d₀ k₀ b₀ h₀
    ((restrictPatch G i₀ j₀).obj Q).e (restrictPatch_e_comparison G i₀ j₀ Q) x
  refine StructuredArrow.isoMk (torsorComparison (d₀ x) Q) ?_
  change ((reindex G (i₁ x)).map g ≫ _) ≫ _ = _
  rw [Category.assoc]
  exact congrArg ((reindex G (i₁ x)).map g ≫ ·) h

/-- The indexed component of a framed global pair agrees, including the
field and the puncture identification, with its direct restriction. -/
def pairDisc (Q : QuotientObject G Z) {P : QuotientObject.Fiber G Z u₀}
    (f : P ⟶ (QuotientObject.pullbackFunctor G Z (u₀).hom).obj Q) (x : s) :
    DiscFrames.onDisc e₁ Q f x ≅ DiscFrames.directPair (i₁ x) (b₀ x) Q f := by
  have h := (pairRestrictions Q).split_transition i₀ j₀ d₀ k₀ b₀ h₀
    ((SectionPatch.toComma G Z i₀ j₀).obj ((QuotientObject.restrictPatch G Z i₀ j₀).obj Q)).hom
    (DiscFrames.pair_transition i₀ j₀ Q) x
  dsimp +instances only [QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc, Functor.toCatHom,
    Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op] at h ⊢
  refine StructuredArrow.isoMk (pairComparison (d₀ x) Q) ?_
  exact (Category.assoc ((QuotientObject.reindex G Z (i₁ x)).map f)
    (((e₁).functor.obj Q).hom x) ((QuotientObject.reindex G Z (b₀ x)).map
      (pairComparison (d₀ x) Q).hom) |>.trans (congrArg ((QuotientObject.reindex G Z (i₁ x)).map f ≫ ·) h))

end Langlands.Ngo.Hitchin.DiscProduct
