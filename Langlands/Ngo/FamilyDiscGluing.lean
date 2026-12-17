import Langlands.Ngo.FamilyDiscChange
import Langlands.GroupScheme.TorsorCartierPatchProof
import Langlands.GroupScheme.TorsorPatchSectionProof

/-! # Gluing torsors with sections on a marked curve in families -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.FamilyDisc

open GroupScheme GroupScheme.FppfTorsor

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  (δ : ∀ x : s, Coordinate X x) (h : CartierDiagramStatement.{u})
  {A B : CommAlgCat.{u} k} (f : A ⟶ B)
  (G : GroupScheme (curve X A)) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom]
  (Z : Over (curve X A)) [ModObj G.X Z] [IsAffineHom Z.hom]

/-- Restriction to the complement and discs, with inverse the gluing functor. -/
def torsorGluing :
    FppfTorsor G ≌ Patch G (intoAway X s hs δ A h) (intoDiscs X A s δ) :=
  torsorEquivalence X s hs δ h A cartierPatchingStatement G

/-- Restriction and gluing with a matching equivariant map to an affine target. -/
def pairGluing :
    QuotientObject G Z ≌ SectionPatch G Z (intoAway X s hs δ A h) (intoDiscs X A s δ) :=
  pairsEquivalence X s hs δ h A cartierPatchingStatement cartierSectionStatement G Z

local instance : IsAffineHom ((baseChange (curveMap X f)).obj G).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (curveMap X f) inferInstance

local instance : Flat ((baseChange (curveMap X f)).obj G).X.hom :=
  inferInstanceAs (Flat (pullback.snd G.X.hom (curveMap X f)))

local instance : LocallyOfFinitePresentation ((baseChange (curveMap X f)).obj G).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom (curveMap X f)))

/-- Changing coefficients on a glued torsor agrees naturally with first pulling
back the two pieces and the puncture identification, then gluing. -/
def torsorGluingIso :
    (torsorGluing X s hs δ h G).inverse ⋙ pullbackFunctor G (curveMap X f) ≅
      Patch.BaseChange.pull G (curveMap X f) _ _ (change X f s hs δ h) ⋙
        (torsorGluing X s hs δ h ((baseChange (curveMap X f)).obj G)).inverse := by
  letI := cartierPatchingStatement G _ _ _ (isCartierPatch X s hs δ h A)
  letI := cartierPatchingStatement ((baseChange (curveMap X f)).obj G) _ _ _
    (isCartierPatch X s hs δ h B)
  exact Patch.BaseChange.glueIso G (curveMap X f) _ _ (change X f s hs δ h)

attribute [local instance] TwistBaseChange.action

local instance : IsAffineHom ((Over.pullback (curveMap X f)).obj Z).hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) Z.hom (curveMap X f) inferInstance

/-- The natural change-of-coefficients comparison for gluing pairs, including
compatibility with all isomorphisms respecting the maps to the target. -/
def pairGluingIso :
    (pairGluing X s hs δ h G Z).inverse ⋙ QuotientObject.pullbackFunctor G Z (curveMap X f) ≅
      Patch.BaseChange.pullPairs G Z (curveMap X f) _ _ (change X f s hs δ h) ⋙
        (pairGluing X s hs δ h ((baseChange (curveMap X f)).obj G)
          ((Over.pullback (curveMap X f)).obj Z)).inverse := by
  letI := QuotientObject.restrictPatch_cartier G Z _ _ cartierPatchingStatement
    cartierSectionStatement (isCartierPatch X s hs δ h A)
  letI := QuotientObject.restrictPatch_cartier ((baseChange (curveMap X f)).obj G)
    ((Over.pullback (curveMap X f)).obj Z) _ _ cartierPatchingStatement
    cartierSectionStatement (isCartierPatch X s hs δ h B)
  exact Patch.BaseChange.gluePairsIso G Z (curveMap X f) _ _ (change X f s hs δ h)

end Langlands.Ngo.FamilyDisc
