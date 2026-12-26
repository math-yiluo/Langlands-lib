import Langlands.Ngo.Hitchin.DiscLoopArrows
import Langlands.Ngo.Hitchin.DiscLoopFactors
import Langlands.Ngo.Hitchin.KostantDiscQuotient

/-! # The product with Springer and Picard loop coordinates -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

section
variable {C : Type (u+1)} [Category.{u} C] {I : Type v}
  (m : C ≌ Discrete I) (Y : Type (u+1)) [Category.{u} Y]

/-- Replace the first factor by discrete labels, keeping the original Hom universe. -/
abbrev byLabels := inducedFunctor (fun x : I × Y => (m.inverse.obj ⟨x.1⟩, x.2))

instance : (byLabels m Y).EssSurj where
  mem_essImage x := ⟨((m.functor.obj x.1).as, x.2),
    ⟨(m.unitIso.app x.1).symm.prod (Iso.refl x.2)⟩⟩
end

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 3400000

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

attribute [local instance] TwistBaseChange.action


variable (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)

local notation "m₀" => loopSpringerEquivalence X R s δ hs a χ h P E q O
local notation "l₀" => loopPicardEquivalence X R s δ hs a χ h P E q O
local notation "p₀" => productMap X R s δ hs a χ h P E
local notation "S₀" => LoopSpringer X R s δ a χ h P q O
local notation "s₀" => loopSmul X R s δ a χ h P E q O

/-- Glue a tuple of local Picard points, forgetting the frame on the open. -/
def loopGlue (z : LoopPicard X R s δ a J) : Picard X J a :=
  (glueTorsors X R s δ hs a J).obj ((l₀).inverse.obj ⟨z⟩)

/-- Glue the Springer modifications and then twist by the Picard factor. -/
def loopProductMap := byLabels m₀ (Picard X J a) ⋙ p₀

local notation "g₀" => loopGlue X R s δ hs a χ h P E q O
local notation "p₁" => loopProductMap X R s δ hs a χ h P E q O

/-- Local translating tuples together with a comparison of their gluing
with the inverse change of global Picard factor. -/
abbrev LoopArrows (x y : S₀) (B B' : Picard X J a) :=
  FramedAction.DiscreteArrows s₀ x y (HiggsFiber.productTorsor B'.inverse B).Q g₀

variable {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X R s hs).hom ≫ a.left) ⊆ rs)

local notation "F₀" => gerbeFrames X R s δ hs a χ h P E he hu hi
local notation "e₁" => torsors X R s δ hs a J
local notation "d₀" => pairFramesEquivalence X R s δ hs a χ h P

local instance : IsGroupoid ((QuotientObject.pseudofunctor (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h)).obj (.mk (Opposite.op (away X R s hs)))) :=
  inferInstanceAs (IsGroupoid (QuotientObject.Fiber (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h) (away X R s hs)))

/-- Every arrow of the global fibre has unique loop coordinates, including
its global isomorphism of torsors. -/
def loopArrowsEquiv (x y : S₀) (B B' : Picard X J a) :
    LoopArrows X R s δ hs a χ h P E q O x y B B' ≃
      ((p₁).obj (x, B) ⟶ (p₁).obj (y, B')) := by
  let D := HiggsFiber.productTorsor B'.inverse B
  let c := FramedAction.discreteArrowsEquiv e₁ d₀ F₀ l₀ m₀ s₀
    (gerbe_loopSmul X R s δ hs a χ h P E q O he hu hi) x y D.Q
  exact c.trans (localArrowsEquiv X R s δ hs a χ h P E F₀
    ((m₀).inverse.obj ⟨x⟩) ((m₀).inverse.obj ⟨y⟩) B B' D)

/-- The groupoid presentation in loop coordinates. -/
def loopDiagonal : ArrowPresentation p₁ where
  Arrow x y := LoopArrows X R s δ hs a χ h P E q O x.1 y.1 x.2 y.2
  realize x y := loopArrowsEquiv X R s δ hs a χ h P E q O he hu hi x.1 y.1 x.2 y.2

include he hu hi in
/-- One and the same tuple translates the local factors forward and the
global factor in the opposite direction. -/
theorem loop_orbits_iff (x y : S₀) (B B' : Picard X J a) :
    (loopDiagonal X R s δ hs a χ h P E q O he hu hi).orbits.r (x, B) (y, B') ↔
      ∃ z : LoopPicard X R s δ a J, s₀ z x = y ∧
        Nonempty ((HiggsFiber.productTorsor B' (g₀ z)).Q ≅ B) := by
  have : IsAffineHom (centralizer X J a).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : Flat (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  change Nonempty (LoopArrows X R s δ hs a χ h P E q O x y B B') ↔ _
  constructor
  · rintro ⟨⟨z, i⟩⟩
    exact ⟨z.val, z.property, (compare_difference_iff B B' (g₀ z.val)).mp ⟨i⟩⟩
  · rintro ⟨z, hz, hB⟩
    obtain ⟨i⟩ := (compare_difference_iff B B' (g₀ z)).mpr hB
    exact ⟨⟨⟨z, hz⟩, i⟩⟩

/-- With puncture sections the loop presentation is essentially surjective. -/
def loopPresentation (ht : PunctureSections X R s δ a J) : ProductPresentation p₁ where
  arrows := loopDiagonal X R s δ hs a χ h P E q O he hu hi
  target := inferInstance
  cover := by
    have := productMap_essSurj_of_punctures X R s δ hs a χ h P E he hu hi ht
    unfold loopProductMap
    infer_instance

end Langlands.Ngo.Hitchin.DiscProduct
