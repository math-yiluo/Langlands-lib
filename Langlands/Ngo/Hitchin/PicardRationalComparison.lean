import Langlands.Ngo.Hitchin.PicardFrameTransport
import Langlands.Ngo.Hitchin.PicardRationalLabels

/-! # Comparing and realizing rationally framed Picard torsors -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k k))) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local notation "R₀" => CommAlgCat.of k k
local notation "U₀" => away X R₀

variable [NoetherianSpace X.left] {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

section
variable (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  (q : ReferenceSections X (CommAlgCat.of k k) s (fun x => δ x) a χ h P) (O : V.left.Opens)

local notation "δ₀" => fun x : s => δ x
local notation "g₀" => loopGlue X R₀ s δ₀ hs a χ h P E q O
local notation "l₀" => frameLoops X R₀ s δ₀ hs a χ h P E q O

theorem rationalLabels_frameLoops (B : Picard X J a) (w : U₀ s hs ⟶ B.X) :
    rationalLabels X δ a B (genericAway X s hs ≫ w) = extendLabels X R₀ s δ a (l₀ B w) := by
  rw [rationalLabels_open]
  unfold frameFamily
  apply congrArg (extendLabels (J := J) X R₀ s δ a)
  funext x
  exact (frameLoops_apply X R₀ s δ₀ hs a χ h P E q O B w x).symm

variable (z : LoopPicard X (CommAlgCat.of k k) s (fun x => δ x) a J)

/-- The generic value of the open frame classified by the identity comparison. -/
def loopRationalFrame : genericTest X ⟶ (g₀ z).X :=
  genericAway X s hs ≫ (frameLoopsEquiv X R₀ s δ₀ hs a χ h P E q O (g₀ z) z (Iso.refl _)).val

theorem rationalLabels_loopRationalFrame :
    rationalLabels X δ a (g₀ z) (loopRationalFrame X δ a χ h P E s hs q O z) =
      extendLabels X R₀ s δ a z := by
  unfold loopRationalFrame
  rw [rationalLabels_frameLoops X δ a χ h P E s hs q O,
    (frameLoopsEquiv X R₀ s δ₀ hs a χ h P E q O (g₀ z) z (Iso.refl _)).property]
end

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

include P E in
theorem rationalLabels_eq_iff (B F : Picard X J a)
    (p : genericTest X ⟶ B.X) (r : genericTest X ⟶ F.X) :
    rationalLabels X δ a B p = rationalLabels X δ a F r ↔
      ∃ f : B ⟶ F, p ≫ f.iso.hom = r := by
  obtain ⟨s, _, hs, w, hw⟩ := exists_spreadAway X ∅ (by simp) p
  obtain ⟨t, hst, ht, v, hv⟩ := exists_spreadAway X s hs r
  let w' := awayShrink X R₀ s hs t ht hst ≫ w
  have hw' : genericAway X t ht ≫ w' = p := by
    unfold w'
    rw [← Category.assoc, away_hom_ext X R₀ s hs
      (genericAway X t ht ≫ awayShrink X R₀ s hs t ht hst) (genericAway X s hs), hw]
  let d := fun x : t => δ x
  let q := geometricReferenceSections X k t d ht a χ h P
  rw [← hw', ← hv, rationalLabels_frameLoops X δ a χ h P E t ht q ⊤,
    rationalLabels_frameLoops X δ a χ h P E t ht q ⊤,
    (extendLabels_injective (J := J) X R₀ t δ a).eq_iff, frameLoops_eq_iff]
  have : IsAffineHom (centralizer X J a).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : IsAffineHom F.X.hom := F.affine
  apply exists_congr
  intro f
  rw [Category.assoc (genericAway X t ht) w' f.iso.hom]
  exact ⟨fun hf => congrArg (genericAway X t ht ≫ ·) hf, genericAway_ext X t ht _ _⟩

end Langlands.Ngo.Hitchin.DiscProduct
