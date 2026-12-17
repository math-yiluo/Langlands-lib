import Langlands.Ngo.FamilyDiscGluing
import Langlands.AlgebraicGeometry.Stacks.IndexedPatch
import Langlands.GroupScheme.TorsorPatchComma
import Langlands.GroupScheme.TorsorQuotientStackProof

/-! # Gluing torsors and pairs from data at the individual marked points -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.FamilyDisc

open GroupScheme GroupScheme.Loop GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks.Coproduct

set_option maxHeartbeats 250000 in
private def pairsComma {S : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z]
    {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D) :
    SectionPatch G Z i j ≌
      Comma ((QuotientObject.pseudofunctor G Z).map i.op.toLoc).toFunctor
        ((QuotientObject.pseudofunctor G Z).map j.op.toLoc).toFunctor := by
  dsimp +instances only [QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc, Functor.toCatHom,
    Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op]
  exact (SectionPatch.toComma G Z i j).asEquivalence

private def torsorsComma {S : Scheme.{u}} (G : GroupScheme S)
    {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D) :
    Patch G i j ≌
      Comma ((pseudofunctor G).map i.op.toLoc).toFunctor
        ((pseudofunctor G).map j.op.toLoc).toFunctor := by
  dsimp +instances only [pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc, Functor.toCatHom,
    Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op]
  exact (Patch.toComma G i j).asEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (R : CommAlgCat.{u} k) (s : Finset X.left)
  (δ : ∀ x : s, Coordinate X x) (x : s)

/-- The disc at one mark as a scheme over the curve family. -/
def discAt : Over (curve X R) := Over.mk (discMap X x R (δ x))

/-- The punctured disc at one mark as a scheme over the curve family. -/
def punctureAt : Over (curve X R) :=
  Over.mk ((puncture (atPoint X x R)).left ≫ discMap X x R (δ x))

def punctureIn : punctureAt X R s δ x ⟶ discAt X R s δ x :=
  Over.homMk (puncture (atPoint X x R)).left rfl

def discι : discAt X R s δ x ⟶ discs X R s δ :=
  Over.homMk (Sigma.ι (fun y : s => whole X y R) x) (ι_discs X R s δ x)

def punctureι : punctureAt X R s δ x ⟶ punctures X R s δ :=
  Over.homMk (Sigma.ι (fun y : s => punctured X y R) x) (by
    change _ ≫ inclusion X R s ≫ (discs X R s δ).hom = _
    rw [ι_inclusion_assoc, ι_discs]
    rfl)

lemma puncture_square : punctureι X R s δ x ≫ intoDiscs X R s δ =
    punctureIn X R s δ x ≫ discι X R s δ x :=
  Over.OverMorphism.ext (ι_inclusion X R s x)

variable (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  (i : punctures X R s δ ⟶ away X R s hs)
  (G : GroupScheme (curve X R)) [IsAffineHom G.X.hom]
  (Z : Over (curve X R)) [ModObj G.X Z]

/-- A torsor away from the marks, a torsor on each disc and one
identification per puncture. -/
abbrev IndexedTorsors :=
  IndexedPatch (pseudofunctor G) i (punctureι X R s δ) (punctureIn X R s δ)

/-- The corresponding data including equivariant maps on all pieces. -/
abbrev IndexedPairs :=
  IndexedPatch (QuotientObject.pseudofunctor G Z) i (punctureι X R s δ) (punctureIn X R s δ)

/-- Splitting the disc torsor and the overlap identification into their
pointwise data requires only the stack property. -/
def splitTorsors : Patch G i (intoDiscs X R s δ) ≌ IndexedTorsors X R s δ hs i G := by
  let e := splitEquivalence (pseudofunctor G) i (intoDiscs X R s δ)
      (discι X R s δ) (punctureι X R s δ) (punctureIn X R s δ) (puncture_square X R s δ)
      (coproductIsCoproduct (fun y : s => whole X y R))
      (coproductIsCoproduct (fun y : s => punctured X y R)) (classifyingStackStatement G)
  exact (torsorsComma G i (intoDiscs X R s δ)).trans e

/-- Splitting the corresponding patch with sections uses descent for
the quotient stack. -/
def splitPairs : SectionPatch G Z i (intoDiscs X R s δ) ≌ IndexedPairs X R s δ hs i G Z := by
  let e := splitEquivalence (QuotientObject.pseudofunctor G Z) i (intoDiscs X R s δ)
      (discι X R s δ) (punctureι X R s δ) (punctureIn X R s δ) (puncture_square X R s δ)
      (coproductIsCoproduct (fun y : s => whole X y R))
      (coproductIsCoproduct (fun y : s => punctured X y R)) (quotientStackStatement G Z)
  exact (pairsComma G Z i (intoDiscs X R s δ)).trans e

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [IsAffineHom Z.hom]

/-- Restriction and gluing from the individual discs for torsors. -/
def indexedTorsorGluing (h : CartierDiagramStatement.{u}) :
    FppfTorsor G ≌ IndexedTorsors X R s δ hs (intoAway X s hs δ R h) G :=
  (torsorGluing X s hs δ h G).trans (splitTorsors X R s δ hs _ G)

/-- Restriction and gluing from the individual discs for torsors with a
section in the associated affine target. -/
def indexedPairGluing (h : CartierDiagramStatement.{u}) :
    QuotientObject G Z ≌ IndexedPairs X R s δ hs (intoAway X s hs δ R h) G Z :=
  (pairGluing X s hs δ h G Z).trans (splitPairs X R s δ hs _ G Z)

end Langlands.Ngo.FamilyDisc
