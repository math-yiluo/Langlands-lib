import Langlands.Ngo.Hitchin.PicardFrameGeneric
import Langlands.Ngo.Hitchin.PicardFrameProduct

/-! # Local classes of a rational Picard frame -/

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

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k k))) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local notation "R₀" => CommAlgCat.of k k
local notation "U₀" => away X R₀

local instance rationalLabelGroup (x : X.left) : CommGroup (localLabel X R₀ δ a J x) :=
  localLabelGroup X R₀ δ a J x

omit [PerfectField k] [IsSeparated X.hom] in
private theorem shrink_generic {s t : Finset X.left}
    (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
    (ht : ∀ x : t, IsClosed ({x.val} : Set X.left)) (hst : s ⊆ t)
    {Z : Over (curve X R₀)} (v : U₀ s hs ⟶ Z) :
    genericAway X t ht ≫ awayShrink X R₀ s hs t ht hst ≫ v = genericAway X s hs ≫ v := by
  rw [← Category.assoc]
  exact congrArg (· ≫ v) (away_hom_ext X R₀ s hs _ _)

variable (B : Picard X J a)

theorem frameFamily_eq_of_generic (s : Finset X.left)
    (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) (w : U₀ s hs ⟶ B.X)
    (t : Finset X.left) (ht : ∀ x : t, IsClosed ({x.val} : Set X.left)) (v : U₀ t ht ⟶ B.X)
    (e : genericAway X s hs ≫ w = genericAway X t ht ≫ v) :
    frameFamily X R₀ s hs δ a B w = frameFamily X R₀ t ht δ a B v := by
  have : IsAffineHom (centralizer X J a).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : IsAffineHom B.X.hom := B.affine
  let r := s ∪ t
  have hr : ∀ x : r, IsClosed ({x.val} : Set X.left) := by
    intro x
    rcases Finset.mem_union.mp x.property with hx | hx
    · exact hs ⟨x.val, hx⟩
    · exact ht ⟨x.val, hx⟩
  have hs' : s ⊆ r := Finset.subset_union_left
  have ht' : t ⊆ r := Finset.subset_union_right
  have he : awayShrink X R₀ s hs r hr hs' ≫ w = awayShrink X R₀ t ht r hr ht' ≫ v := by
    apply genericAway_ext X r hr
    rw [shrink_generic X hs hr hs' w, shrink_generic X ht hr ht' v, e]
  unfold frameFamily
  rw [← extendLabels_shrink X R₀ s hs δ a B w r hr hs',
    ← extendLabels_shrink X R₀ t ht δ a B v r hr ht', he]

variable [NoetherianSpace X.left]

private theorem exists_rationalLabels (p : genericTest X ⟶ B.X) :
    ∃ z : (∀ x, localLabel X R₀ δ a J x),
      ∀ (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
      (v : U₀ s hs ⟶ B.X), genericAway X s hs ≫ v = p →
        frameFamily X R₀ s hs δ a B v = z := by
  obtain ⟨t, _, ht, w, he⟩ := exists_spreadAway X ∅ (by simp) p
  refine ⟨frameFamily X R₀ t ht δ a B w, ?_⟩
  intro s hs v h
  exact frameFamily_eq_of_generic X δ a B s hs v t ht w (h.trans he.symm)

/-- Local classes of a torsor with a specified section over the function field. -/
def rationalLabels (p : genericTest X ⟶ B.X) : ∀ x, localLabel X R₀ δ a J x :=
  (exists_rationalLabels X δ a B p).choose

theorem rationalLabels_open (s : Finset X.left)
    (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) (w : U₀ s hs ⟶ B.X) :
    rationalLabels X δ a B (genericAway X s hs ≫ w) = frameFamily X R₀ s hs δ a B w :=
  ((exists_rationalLabels X δ a B _).choose_spec s hs w rfl).symm

theorem rationalLabels_finite (p : genericTest X ⟶ B.X) :
    {x | rationalLabels X δ a B p x ≠ 1}.Finite := by
  obtain ⟨t, _, ht, w, e⟩ := exists_spreadAway X ∅ (by simp) p
  rw [← e, rationalLabels_open]
  apply t.finite_toSet.subset
  intro x hx
  change x ∈ t
  by_contra hn
  apply hx
  unfold frameFamily extendLabels
  rw [dite_eq_right hn]
  rfl

variable {B} {D : Picard X J a}

theorem rationalLabels_product (T : ContractedProduct B D)
    (p : genericTest X ⟶ B.X) (q : genericTest X ⟶ D.X) :
    rationalLabels X δ a T.Q (lift p q ≫ T.q) =
      rationalLabels X δ a B p * rationalLabels X δ a D q := by
  obtain ⟨s, _, hs, w, hw⟩ := exists_spreadAway X ∅ (by simp) p
  obtain ⟨t, hst, ht, v, hv⟩ := exists_spreadAway X s hs q
  let w' := awayShrink X R₀ s hs t ht hst ≫ w
  have hw' : genericAway X t ht ≫ w' = p := (shrink_generic X hs ht hst w).trans hw
  rw [← hw', ← hv, ← comp_lift_assoc, rationalLabels_open, rationalLabels_open,
    rationalLabels_open, frameFamily_product]

end Langlands.Ngo.Hitchin.DiscProduct
