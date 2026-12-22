import Langlands.Ngo.Hitchin.DiscFrames
import Langlands.Ngo.Hitchin.PicardActionCoherence
import Langlands.GroupScheme.TrivialTorsor

/-! # Gluing and twisting with a fixed reference pair -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

section
variable {I : Type u} {U T : Type (u+1)} [Category.{u} U] [Category.{u} T]
  {V W : I → Type (u+1)} [∀ i, Category.{u} (V i)] [∀ i, Category.{u} (W i)]
  {L : ∀ i, U ⥤ W i} {D : ∀ i, V i ⥤ W i} (e : T ≌ DiscFrames.Patches L D) (P : T)

abbrev onOpen := e.functor ⋙ DiscFrames.away L D

abbrev factors := DiscFrames.Modifications L D ((onOpen e).obj P)

def framedEquivalence [IsGroupoid U] : factors e P ≌
    StructuredArrow ((onOpen e).obj P) (onOpen e) :=
  DiscFrames.equivalence L D _ e

def glue : factors e P ⥤ T := DiscFrames.glue e ((onOpen e).obj P)

end

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R))

/-- Map of the individual puncture to the complement. -/
abbrev punctureOpen (i : s) : punctureAt X R s δ i ⟶ away X R s hs :=
  punctureι X R s δ i ≫ intoAway X s hs δ R cartierDiagramStatement

section Pairs
variable {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [IsAffineHom χ.left]

abbrev restrictPair := onOpen (higgsDiscGluing X R s δ hs a χ h)

variable (P : HiggsFiber X a χ h)

/-- The product of modifications relative to the chosen reference pair. -/
abbrev PairFactors := factors (higgsDiscGluing X R s δ hs a χ h) P

/-- Local modifications are equivalent to global pairs framed on the complement. -/
def pairEquivalence : PairFactors X R s δ hs a χ h P ≌
    StructuredArrow ((restrictPair X R s δ hs a χ h).obj P) (restrictPair X R s δ hs a χ h) := by
  let F := QuotientObject.pseudofunctor (familyGroup X G (test R)) (HiggsFiber.fieldSpace a χ h)
  have : IsGroupoid (F.obj (.mk (Opposite.op (away X R s hs)))) :=
    inferInstanceAs (IsGroupoid (QuotientObject.Fiber (familyGroup X G (test R))
      (HiggsFiber.fieldSpace a χ h) (away X R s hs)))
  exact framedEquivalence (higgsDiscGluing X R s δ hs a χ h) P

/-- The first gluing functor in the product construction. -/
def gluePairs : PairFactors X R s δ hs a χ h P ⥤ HiggsFiber X a χ h :=
  glue (higgsDiscGluing X R s δ hs a χ h) P

/-- Glue the modified pair and twist by a global centralizer torsor. -/
def productMap {J : CommGroupScheme C.left} [IsAffineHom J.X.hom]
    (E : StabilizerEvaluation (G := G) b χ J.toGrp) :
    PairFactors X R s δ hs a χ h P × Picard X J a ⥤ HiggsFiber X a χ h :=
  CategoryTheory.Prod.swap _ _ ⋙ ((𝟭 _).prod (gluePairs X R s δ hs a χ h P)) ⋙
    picardAction E a h

end Pairs

section Torsors
variable (J : CommGroupScheme C.left)

abbrev openTorsors (i : s) := FppfTorsor.reindex (centralizer X J a).toGrp
  (punctureOpen X R s δ hs i)

abbrev discTorsors (i : s) := FppfTorsor.reindex (centralizer X J a).toGrp
  (punctureIn X R s δ i)

local notation "L" => openTorsors X R s δ hs a J
local notation "D" => discTorsors X R s δ a J

variable [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

/-- Centralizer torsor restriction written with the two families of puncture functors. -/
def torsors : Picard X J a ≌ DiscFrames.Patches L D :=
  picardDiscGluing X R s δ hs a J

abbrev restrictTorsor := (torsors X R s δ hs a J).functor ⋙ DiscFrames.away L D

/-- The trivial global centralizer torsor. -/
abbrev unit : Picard X J a := by
  have : Flat (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  exact FppfTorsor.trivial _

/-- Product of centralizer torsor modifications relative to the trivial torsor. -/
abbrev PicardFactors := DiscFrames.Modifications L D
  ((restrictTorsor X R s δ hs a J).obj (unit X R a J))

/-- The global torsors trivialized on the complement are classified by the product. -/
def torsorEquivalence : PicardFactors X R s δ hs a J ≌
    StructuredArrow ((restrictTorsor X R s δ hs a J).obj (unit X R a J))
      (restrictTorsor X R s δ hs a J) :=
  DiscFrames.equivalence L D _ (torsors X R s δ hs a J)

/-- The second gluing functor in the product construction. -/
def glueTorsors : PicardFactors X R s δ hs a J ⥤ Picard X J a :=
  DiscFrames.glue (torsors X R s δ hs a J) ((restrictTorsor X R s δ hs a J).obj (unit X R a J))

end Torsors
end Langlands.Ngo.Hitchin.DiscProduct
