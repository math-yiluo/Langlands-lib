import Langlands.Ngo.Hitchin.FieldSpace
import Langlands.Ngo.FamilyDiscIndexed
import Langlands.Ngo.FamilyDiscPatchProof

/-! # Patching the Hitchin fibre and its Picard groupoid -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R))

section Pair
variable {G : GroupScheme X.left} {V : Over X.left} [ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom]

local instance : IsAffineHom (familyGroup X G (test R)).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X (test R)).hom inferInstance

/-- A pair with prescribed characteristic away from the marks and on each disc,
with compatible isomorphisms on individual punctures. -/
abbrev HiggsPatches :=
  IndexedPairs X R s δ hs (intoAway X s hs δ R cartierDiagramStatement)
    (familyGroup X G (test R)) (HiggsFiber.fieldSpace a χ h)

/-- Restriction of the fixed Hitchin fibre to the individual pieces and gluing back. -/
def higgsDiscGluing [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left] :
    HiggsFiber X a χ h ≌ HiggsPatches X R s δ hs a χ h := by
  have : Flat (familyGroup X G (test R)).X.hom :=
    inferInstanceAs (Flat (pullback.snd G.X.hom (family X (test R)).hom))
  have : LocallyOfFinitePresentation (familyGroup X G (test R)).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom (family X (test R)).hom))
  exact (HiggsFiber.fixedFieldEquivalence a χ h).trans
    (indexedPairGluing X R s δ hs (familyGroup X G (test R))
      (HiggsFiber.fieldSpace a χ h) cartierDiagramStatement)

end Pair

section Torsor
variable (J : CommGroupScheme C.left) [IsAffineHom J.X.hom]

local instance : IsAffineHom (centralizer X J a).toGrp.X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance

/-- Torsors for the pulled back centralizer away from the marks and on each
individual disc, with identifications on the punctures. -/
abbrev PicardPatches :=
  IndexedTorsors X R s δ hs (intoAway X s hs δ R cartierDiagramStatement)
    (centralizer X J a).toGrp

/-- The corresponding gluing equivalence for the Picard groupoid. -/
def picardDiscGluing [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom] :
    Picard X J a ≌ PicardPatches X R s δ hs a J := by
  have : Flat (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  exact indexedTorsorGluing X R s δ hs (centralizer X J a).toGrp cartierDiagramStatement

end Torsor
end Langlands.Ngo.Hitchin
