import Langlands.Ngo.Hitchin.RigidifiedFamily
import Langlands.Ngo.Hitchin.LoopProductBounds

/-! # Proper representatives with an unframed family of global torsors -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry CategoryTheory.Limits Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks Langlands.AlgebraicGeometry.Stacks.PointGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 3400000

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (Ω : Type u) [Field Ω] [Algebra k Ω]
  (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k Ω)))
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Smooth J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

attribute [local instance] TwistBaseChange.action
variable (q : ReferenceSections X (CommAlgCat.of k Ω) s δ a χ h P) (O : V.left.Opens)

namespace LoopQuotient

variable {X Ω s δ hs a χ h P E q O}
local notation "R₀" => CommAlgCat.of k Ω
local notation "t₀" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))
local notation "L₀" => LoopPicard X R₀ s δ a J
local notation "g₀" => loopGlue X R₀ s δ hs a χ h P E q O

variable [IsAlgClosed Ω] {x : test (CommAlgCat.of k Ω) ⟶ X} (W : RigidifiedRepresentation X J a x)
  {N : GroupScheme (Spec (CommRingCat.of Ω))} [IsAffineHom N.X.hom] [Smooth N.X.hom]
  {Y : Over (Spec (CommRingCat.of Ω))} (L : SchemeAction N Y)
  (g : N.X ⟶ W.group.X) (hg : IsMonHom g)

local notation "B₀" => RigidifiedRepresentation.residualProduct W N Y L g hg
local notation "F₀" => RigidifiedRepresentation.residualFrameModel W N Y L g hg

local instance smoothLocal : Smooth (B₀).localGroup.X.hom := ‹Smooth N.X.hom›
local instance affineLocal : IsAffineHom (B₀).localGroup.X.hom := ‹IsAffineHom N.X.hom›
local instance smoothFrames : Smooth (B₀).frames.X.hom :=
  MorphismProperty.pullback_snd (P := @Smooth) _ (mark X x) (centralizer_smooth X J a)
local instance affineFrames : IsAffineHom (B₀).frames.X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ (mark X x)
    (MorphismProperty.pullback_snd (P := @IsAffineHom) _ a.left ‹IsAffineHom J.X.hom›)

variable (D : LoopQuotient X (CommAlgCat.of k Ω) s δ a χ h P E q O
    (W.residualProduct N Y L g hg) (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))))
  (gluing : ∀ l : LoopPicard X (CommAlgCat.of k Ω) s δ a J,
    Nonempty (W.unframedPoint (D.project l ≫ g) ≅ loopGlue X (CommAlgCat.of k Ω) s δ hs a χ h P E q O l))
  {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k Ω) s hs).hom ≫ a.left) ⊆ rs)
  (ht : PunctureSections X (CommAlgCat.of k Ω) s δ a J)

/-- It suffices to realize the global bound by a family of unframed torsors.
The global point comparison only needs to hold up to isomorphism. -/
def rigidifiedRepresentatives (K : LoopBounds X Ω s δ hs a χ h P E q O)
    (y : K.localScheme ⟶ Y) (hy : ∀ i, i ≫ y = D.reduce (K.localPoint i))
    (A : Obj (parameterStack X J a) K.globalScheme)
    (hA : ∀ j, Nonempty (parameterValue A j ≅ K.globalPoint j)) :
    (D.quotientPoints F₀ gluing he hu hi ht).Representatives := by
  letI : ModObj (B₀).frames.X (B₀).framed.X := W.framingAction
  refine D.representatives F₀ gluing he hu hi ht
    (fun {_} m z => W.framingAction_apply m z) K y hy (W.orbitFamily A) ?_
  intro j
  obtain ⟨z, hz, ⟨e⟩⟩ := W.framePresentationAt A j
  exact ⟨z, hz, ⟨e ≪≫ (hA j).some⟩⟩

local notation "a₀" => actionAt X Ω s δ a χ h P E q O

/-- Assemble the individual local bounds and a single unframed family
on a proper scheme into a proper family covering the quotient on points. -/
def properFamilyOfLocal (H : Set L₀)
    (U : ∀ i : s, LocalBound Ω (a₀ i) ((fun l : L₀ => l i) '' H))
    (y : (LocalBound.pi U).scheme ⟶ Y)
    (hy : ∀ i, i ≫ y = D.reduce ((LocalBound.pi U).point i))
    (Z : Over (Spec (CommRingCat.of Ω))) (hp : IsProper Z.hom)
    (A : Obj (parameterStack X J a) Z)
    (hv : ∀ Q : Picard X J a, ∃ w ∈ H, ∃ j : t₀ ⟶ Z,
      Nonempty ((HiggsFiber.productTorsor (parameterValue A j) (g₀ w)).Q ≅ Q)) :
    ProperFamily (B₀).quotient := by
  let K := LoopBounds.ofLocal X Ω s δ hs a χ h P E q O H U Z hp (parameterValue A) hv
  let r := rigidifiedRepresentatives W L g hg D gluing he hu hi ht K y hy A
    (fun _ => ⟨Iso.refl _⟩)
  letI := (B₀).action
  exact ProductPresentation.QuotientPoints.properFamily _ r

end LoopQuotient
end Langlands.Ngo.Hitchin.DiscProduct
