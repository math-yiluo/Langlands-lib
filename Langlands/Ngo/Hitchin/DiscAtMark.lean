import Langlands.Ngo.Hitchin.DiscComponents
import Langlands.Ngo.Hitchin.DiscDirect

/-! # Direct restrictions of the three tuples at a mark -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

attribute [local instance] TwistBaseChange.action

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  {G H : GroupScheme (curve X R)} [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom H.X.hom] [Flat H.X.hom]
  [LocallyOfFinitePresentation H.X.hom] {Z : Over (curve X R)} [ModObj G.X Z] [IsAffineHom Z.hom]
  {T : Type (u+1)} [Category.{u} T] (e : T ≌ QuotientObject G Z) (I : FppfTorsor H) (P : T)
  (t : FppfTorsor H × T ⥤ T)

local notation "u₀" => away X R s hs
local notation "i₁" => punctureOpen X R s δ hs
local notation "j₂" => punctureIn X R s δ
local notation "e₁" => indexedTorsorGluing X R s δ hs H cartierDiagramStatement
local notation "p₀" => indexedPairGluing X R s δ hs G Z cartierDiagramStatement
local notation "e₀" => CategoryTheory.Equivalence.trans e p₀
local notation "j₀" => FppfTorsor.pullbackFunctor H (Over.hom u₀)
local notation "r₀" => Functor.comp (Equivalence.functor e)
  (QuotientObject.pullbackFunctor G Z (Over.hom u₀))
local notation "j₁" => onOpen e₁
local notation "r₁" => onOpen e₀
local notation "q₀" => Functor.obj (Equivalence.functor e)

/-- Three comparison isomorphisms on one disc, using direct pullbacks of
the global objects. The equivalence `e` presents pairs as quotient objects. -/
structure AtMark (F : FramedAction j₀ r₀ ((j₀).obj I) ((r₀).obj P) t) (x : s)
    (L : StructuredArrow ((reindex H (i₁ x)).obj ((j₀).obj I)) (reindex H (j₂ x)))
    (M N : StructuredArrow ((QuotientObject.reindex G Z (i₁ x)).obj ((r₀).obj P))
      (QuotientObject.reindex G Z (j₂ x))) where
  B : FppfTorsor H
  Q : T
  g : (j₀).obj I ⟶ (j₀).obj B
  f : (r₀).obj P ⟶ (r₀).obj Q
  left : L ≅ DiscFrames.directTorsor (i₁ x) (j₂ x) B g
  right : M ≅ DiscFrames.directPair (i₁ x) (j₂ x) (q₀ Q) f
  result : N ≅ DiscFrames.directPair (i₁ x) (j₂ x) (q₀ (t.obj (B, Q))) (F.identify B Q f g)

/-- Express the frame action over the actual pullbacks to the open. -/
def markFrames (F : FramedAction j₁ r₁ ((j₁).obj I) ((r₁).obj P) t) :
    FramedAction j₀ r₀ ((j₀).obj I) ((r₀).obj P) t := by
  dsimp +instances only [QuotientObject.pseudofunctor, FppfTorsor.pseudofunctor,
    LocallyDiscrete.mkPseudofunctor, pseudofunctorOfIsLocallyDiscrete, Cat.str, Cat.of,
    Bundled.of, Opposite.unop_op] at F
  exact F

def markTorsor (L : factors e₁ I) (x : s) :
    StructuredArrow ((reindex H (i₁ x)).obj ((j₀).obj I)) (reindex H (j₂ x)) := L x

def markPair (M : factors e₀ P) (x : s) :
    StructuredArrow ((QuotientObject.reindex G Z (i₁ x)).obj ((r₀).obj P))
      (QuotientObject.reindex G Z (j₂ x)) := by
  unfold factors at M
  dsimp +instances only [QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc, Functor.toCatHom,
    Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op] at M
  exact M x

/-- Compare one pair modification with its direct model, given an indexed comparison. -/
def markPairIso (M : factors e₀ P) (Q : T) (f : (r₁).obj P ⟶ (r₁).obj Q) (x : s)
    (m : M x ≅ DiscFrames.onDisc e₀ Q f x) :
    markPair X R s δ hs e P M x ≅ DiscFrames.directPair (i₁ x) (j₂ x) (q₀ Q) f := by
  have z := pairDisc X R s δ hs (q₀ Q) f x
  dsimp +instances only [QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc, Functor.toCatHom,
    Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op] at m z
  exact m ≪≫ z

/-- Read off the direct restrictions from a simultaneous indexed presentation. -/
def atMark (F : FramedAction j₁ r₁ ((j₁).obj I) ((r₁).obj P) t)
    (L : factors e₁ I) (M N : factors e₀ P)
    (c : FramedAction.Components e₁ e₀ F L M N) (x : s) :
    AtMark X R s δ hs e I P t (markFrames X R s δ hs e I P t F) x
      (markTorsor X R s δ hs I L x) (markPair X R s δ hs e P M x) (markPair X R s δ hs e P N x) := by
  refine ⟨c.R, c.Q, c.g, c.f, ?_, ?_, ?_⟩
  · exact c.left x ≪≫ torsorDisc X R s δ hs c.R c.g x
  · exact markPairIso X R s δ hs e P M c.Q c.f x (c.right x)
  · exact markPairIso X R s δ hs e P N (t.obj (c.R, c.Q))
      (F.identify c.R c.Q c.f c.g) x (c.result x)

end Langlands.Ngo.Hitchin.DiscProduct
