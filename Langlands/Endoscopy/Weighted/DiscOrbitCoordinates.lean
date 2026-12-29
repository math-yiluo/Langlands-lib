import Langlands.Endoscopy.Weighted.LoopOrbitCoordinates
import Langlands.Ngo.Hitchin.DiscLoopProduct

/-! # Loop presentation of the Higgs fibre for principal orbit counting -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.Endoscopy.Weighted (LoopPresentation)

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8000

/-- Choosing one comparison of two commutative torsors identifies the space
of all comparisons with the global sections of the group. -/
def isoSections {S : Scheme.{u}} {H : GroupScheme S} [IsCommMonObj H.X]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {B D : FppfTorsor H} (i : B ≅ D) : (B ≅ D) ≃ (Over.mk (𝟙 S) ⟶ H.X) := by
  let t := tensorEquivalence B
  let e : t.inverse.obj B ≅ trivial H := asIso (B.evaluation (tensorTorsors B.inverse B))
  exact (Groupoid.isoEquivHom B D).trans <| i.symm.homToEquiv.trans <|
    (t.fullyFaithfulInverse.homEquiv (X := B) (Y := B)).trans <|
      e.homFromEquiv.trans <| e.homToEquiv.trans (trivial H).trivializationEquiv

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)
  {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X R s hs).hom ≫ a.left) ⊆ rs)
  (ht : PunctureSections X R s δ a J)

attribute [local instance] TwistBaseChange.action

local notation "g₀" => loopGlue X R s δ hs a χ h P E q O
local notation "p₀" => loopProductMap X R s δ hs a χ h P E q O

/-- The disc product with the loops and the Picard comparisons separated. -/
def orbitPresentation : LoopPresentation (HiggsFiber X a χ h)
    (LoopSpringer X R s δ a χ h P q O) (Picard X J a) (LoopPicard X R s δ a J) where
  pair x B := (p₀).obj (x, B)
  cover W := by
    have hcov := (loopPresentation X R s δ hs a χ h P E q O he hu hi ht).cover
    obtain ⟨⟨x, B⟩, ⟨e⟩⟩ := hcov.mem_essImage W
    exact ⟨x, B, ⟨e.symm⟩⟩
  move := loopSmul X R s δ a χ h P E q O
  Change z B D := g₀ z ≅ (HiggsFiber.productTorsor D.inverse B).Q
  arrows := loopArrowsEquiv X R s δ hs a χ h P E q O he hu hi

local notation "L₀" => orbitPresentation X R s δ hs a χ h P E q O he hu hi ht

variable (z : LoopPicard X R s δ a J) (B D : Picard X J a)

theorem orbit_change_iff : Nonempty ((L₀).Change z B D) ↔
    Nonempty ((HiggsFiber.productTorsor D (g₀ z)).Q ≅ B) := by
  have : IsAffineHom (centralizer X J a).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : Flat (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  exact compare_difference_iff B D (g₀ z)

/-- After a single change has been found, all changes above its loop
are indexed by global sections of the regular centralizer. -/
def orbitChangeSections (i : (L₀).Change z B D) :
    (L₀).Change z B D ≃ (Over.mk (𝟙 _) ⟶ (centralizer X J a).toGrp.X) := by
  have : IsAffineHom (centralizer X J a).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : Flat (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  exact isoSections (B := g₀ z) (D := (HiggsFiber.productTorsor D.inverse B).Q) i

end Langlands.Ngo.Hitchin.DiscProduct
