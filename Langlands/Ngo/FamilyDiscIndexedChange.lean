import Langlands.Ngo.FamilyDiscIndexed

/-! # Changing coefficients in patching data indexed by the marked points -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.FamilyDisc

open GroupScheme GroupScheme.FppfTorsor

section

variable {P Q I J C D : Type*} [Category* P] [Category* Q] [Category* I] [Category* J]
  [Category* C] [Category* D]
  (a : P ≌ I) (b : Q ≌ J) (f : P ⥤ Q)

private def transport (a : P ≌ I) (b : Q ≌ J) (f : P ⥤ Q) : I ⥤ J :=
  a.inverse ⋙ f ⋙ b.functor

private def transportGluing (g : P ⥤ C) (h : Q ⥤ D) (p : C ⥤ D)
    (e : g ⋙ p ≅ f ⋙ h) :
    (a.inverse ⋙ g) ⋙ p ≅ transport a b f ⋙ b.inverse ⋙ h :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft a.inverse e ≪≫
    Functor.isoWhiskerLeft a.inverse (Functor.isoWhiskerLeft f (b.funInvIdAssoc h).symm) ≪≫
    Functor.isoWhiskerLeft a.inverse (Functor.associator f b.functor (b.inverse ⋙ h)).symm ≪≫
    (Functor.associator a.inverse (f ⋙ b.functor) (b.inverse ⋙ h)).symm

end

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  (δ : ∀ x : s, Coordinate X x) (h : CartierDiagramStatement.{u})
  {A B : CommAlgCat.{u} k} (f : A ⟶ B)
  (G : GroupScheme (curve X A)) [IsAffineHom G.X.hom]
  (Z : Over (curve X A)) [ModObj G.X Z]

local instance : IsAffineHom ((baseChange (curveMap X f)).obj G).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (curveMap X f) inferInstance

attribute [local instance] TwistBaseChange.action

/-- Assemble the individual torsors on the disjoint union, change coefficients
there and restrict back to each component. -/
def indexedTorsorChange :
    IndexedTorsors X A s δ hs (intoAway X s hs δ A h) G ⥤
      IndexedTorsors X B s δ hs (intoAway X s hs δ B h) ((baseChange (curveMap X f)).obj G) :=
  transport (splitTorsors X A s δ hs _ G) (splitTorsors X B s δ hs _ _)
    (Patch.BaseChange.pull G (curveMap X f) _ _ (change X f s hs δ h))

/-- Change coefficients on point-indexed torsor patches with equivariant maps. -/
def indexedPairChange :
    IndexedPairs X A s δ hs (intoAway X s hs δ A h) G Z ⥤
      IndexedPairs X B s δ hs (intoAway X s hs δ B h) ((baseChange (curveMap X f)).obj G)
        ((Over.pullback (curveMap X f)).obj Z) :=
  transport (splitPairs X A s δ hs _ G Z) (splitPairs X B s δ hs _ _ _)
    (Patch.BaseChange.pullPairs G Z (curveMap X f) _ _ (change X f s hs δ h))

/-- Splitting a torsor patch is compatible with coefficient change. -/
def splitTorsorsChangeIso :
    (splitTorsors X A s δ hs _ G).functor ⋙ indexedTorsorChange X s hs δ h f G ≅
      Patch.BaseChange.pull G (curveMap X f) _ _ (change X f s hs δ h) ⋙
        (splitTorsors X B s δ hs _ _).functor :=
  (splitTorsors X A s δ hs _ G).funInvIdAssoc _

/-- Splitting a patch of pairs is compatible with coefficient change. -/
def splitPairsChangeIso :
    (splitPairs X A s δ hs _ G Z).functor ⋙ indexedPairChange X s hs δ h f G Z ≅
      Patch.BaseChange.pullPairs G Z (curveMap X f) _ _ (change X f s hs δ h) ⋙
        (splitPairs X B s δ hs _ _ _).functor :=
  (splitPairs X A s δ hs (intoAway X s hs δ A h) G Z).funInvIdAssoc
    (Patch.BaseChange.pullPairs G Z (curveMap X f) _ _ (change X f s hs δ h) ⋙
      (splitPairs X B s δ hs (intoAway X s hs δ B h) ((baseChange (curveMap X f)).obj G)
        ((Over.pullback (curveMap X f)).obj Z)).functor)

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [IsAffineHom Z.hom]

local instance : Flat ((baseChange (curveMap X f)).obj G).X.hom :=
  inferInstanceAs (Flat (pullback.snd G.X.hom (curveMap X f)))

local instance : LocallyOfFinitePresentation ((baseChange (curveMap X f)).obj G).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom (curveMap X f)))

local instance : IsAffineHom ((Over.pullback (curveMap X f)).obj Z).hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) Z.hom (curveMap X f) inferInstance

/-- Coefficient change commutes with gluing from the separate discs. -/
def indexedTorsorGluingIso :
    (indexedTorsorGluing X A s δ hs G h).inverse ⋙ pullbackFunctor G (curveMap X f) ≅
      indexedTorsorChange X s hs δ h f G ⋙
        (indexedTorsorGluing X B s δ hs ((baseChange (curveMap X f)).obj G) h).inverse :=
  transportGluing (splitTorsors X A s δ hs _ G) (splitTorsors X B s δ hs _ _)
    _ _ _ _ (torsorGluingIso X s hs δ h f G)

/-- The comparison for pairs is natural on isomorphisms on the complement and
each disc which preserve the equivariant maps and the puncture identifications. -/
def indexedPairGluingIso :
    (indexedPairGluing X A s δ hs G Z h).inverse ⋙ QuotientObject.pullbackFunctor G Z (curveMap X f) ≅
      indexedPairChange X s hs δ h f G Z ⋙
        (indexedPairGluing X B s δ hs ((baseChange (curveMap X f)).obj G)
          ((Over.pullback (curveMap X f)).obj Z) h).inverse := by
  dsimp +instances only [indexedPairGluing, Equivalence.trans, indexedPairChange]
  exact transportGluing
    (splitPairs X A s δ hs (intoAway X s hs δ A h) G Z)
    (splitPairs X B s δ hs (intoAway X s hs δ B h) ((baseChange (curveMap X f)).obj G)
      ((Over.pullback (curveMap X f)).obj Z))
    (Patch.BaseChange.pullPairs G Z (curveMap X f) _ _ (change X f s hs δ h))
    (pairGluing X s hs δ h G Z).inverse
    (pairGluing X s hs δ h ((baseChange (curveMap X f)).obj G)
      ((Over.pullback (curveMap X f)).obj Z)).inverse
    (QuotientObject.pullbackFunctor G Z (curveMap X f)) (pairGluingIso X s hs δ h f G Z)

end Langlands.Ngo.FamilyDisc
