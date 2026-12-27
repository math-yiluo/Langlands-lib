import Langlands.Endoscopy.Rigid.Global.FundamentalCompletion

/-! # Comparison of fundamental group maps at a completion -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Field

variable {k : Type u} [Field k] (E : Type u) [Field E] [Algebra k E] [IsSepClosure k E]
  {G H : GroupScheme (Spec (CommRingCat.of k))} (a : Choice k G) (b : Choice k H)

/-- Canonical passage between quotient presentations of one fundamental group. -/
def changePresentation (c : Choice k G) : a.atChoice E ≃ₗ[ℤ] c.atChoice E :=
  LinearEquiv.ofBijective (a.comparison E c)
    ((algebraicFundamentalGroupComparison k E G a.isCover.isConnectedReductive).1 a c).2.2.1

theorem changePresentation_action (c : Choice k G) (σ : Gal(E/k)) (x : a.atChoice E) :
    changePresentation E a c (a.galoisRepresentation E σ x) =
      c.galoisRepresentation E σ (changePresentation E a c x) :=
  ((algebraicFundamentalGroupComparison k E G a.isCover.isConnectedReductive).1 a c).2.2.2.1 σ x

theorem changePresentation_map (c : Choice k G) (d : Choice k H) (f : G ⟶ H) (x : a.atChoice E) :
    changePresentation E b d (a.mapTo E b f x) = c.mapTo E d f (changePresentation E a c x) :=
  DFunLike.congr_fun ((algebraicFundamentalGroupMap k E G H a.isCover.isConnectedReductive
    b.isCover.isConnectedReductive a b f).2.2.2 c d) x

theorem mapTo_factor (f : G ⟶ H) (e : a.torus ⟶ b.torus)
    (he : a.inclusion ≫ f = CommGroupScheme.groupHom e ≫ b.inclusion) (x : a.lattice E) :
    a.mapTo E b f (a.projection E x) = b.projection E (latticeMap e x) := by
  let r := (CommGroupScheme.baseChange (algebraBaseMap k E)).map e
  have hr : a.IsTorusFactorization E b f r := by
    let B := GroupScheme.baseChange (algebraBaseMap k E)
    change B.map a.inclusion ≫ B.map f = B.map (CommGroupScheme.groupHom e) ≫ B.map b.inclusion
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  have h := (algebraicFundamentalGroupMap k E G H a.isCover.isConnectedReductive
    b.isCover.isConnectedReductive a b f).2.1.2 b r hr x
  rw [(algebraicFundamentalGroupComparison k E H b.isCover.isConnectedReductive).2.1 b] at h
  exact h

end Field

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  (v : Place F) {G H : GroupScheme (Spec (CommRingCat.of F))}
  (a : Choice F G) (b : Choice F H)

local notation "K" => AlgebraicClosure F
local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "B" => GroupScheme.baseChange (algebraBaseMap F (Completion v))

theorem completionAtChoice_map (f : G ⟶ H) (e : a.torus ⟶ b.torus)
    (he : a.inclusion ≫ f = CommGroupScheme.groupHom e ≫ b.inclusion) (x : a.atChoice K) :
    completionAtChoice ιF v b (a.mapTo K b f x) =
      (completedChoice v a).mapTo M (completedChoice v b) (atCompletion v f)
        (completionAtChoice ιF v a x) := by
  have he' : (completedChoice v a).inclusion ≫ atCompletion v f =
      CommGroupScheme.groupHom (completionMap v e) ≫ (completedChoice v b).inclusion := by
    change (B).map a.inclusion ≫ (B).map f =
      (B).map (CommGroupScheme.groupHom e) ≫ (B).map b.inclusion
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  obtain ⟨y, rfl⟩ := (a.corootImage K).mkQ_surjective x
  change completionAtChoice ιF v b (a.mapTo K b f (a.projection K y)) =
    (completedChoice v a).mapTo M (completedChoice v b) (atCompletion v f)
      (completionAtChoice ιF v a (a.projection K y))
  rw [mapTo_factor K a b f e he, completionAtChoice_projection, completionAtChoice_projection,
    mapTo_factor M _ _ _ _ he', completionLattice_map ιF v e a.isMaximal.1 b.isMaximal.1]
  rfl

/-- Transport to matching maximal tori, extend cocharacters, and return
to the fixed local presentation of the fundamental group. -/
def fundamentalCompletion (hG : IsConnectedReductive G) :
    fundamentalGroup F G K hG ≃ₗ[ℤ]
      fundamentalGroup L ((B).obj G) M (connectedReductiveFieldExtensionStatement F L G hG) :=
  ((changePresentation K (chosenChoice F G hG) a).trans (completionAtChoice ιF v a)).trans
    (changePresentation M (completedChoice v a)
      (chosenChoice L _ (connectedReductiveFieldExtensionStatement F L G hG)))

theorem fundamentalCompletion_action (hG : IsConnectedReductive G)
    (σ : Gal(M/L)) (x : fundamentalGroup F G K hG) :
    fundamentalCompletion ιF v a hG (fundamentalGroupGalois F G K hG (decomp ιF v σ) x) =
      fundamentalGroupGalois L ((B).obj G) M (connectedReductiveFieldExtensionStatement F L G hG)
        σ (fundamentalCompletion ιF v a hG x) := by
  simp only [fundamentalCompletion, LinearEquiv.trans_apply, fundamentalGroupGalois,
    changePresentation_action, completionAtChoice_action]

theorem fundamentalCompletion_map (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) (e : a.torus ⟶ b.torus)
    (he : a.inclusion ≫ f = CommGroupScheme.groupHom e ≫ b.inclusion)
    (x : fundamentalGroup F G K hG) :
    fundamentalCompletion ιF v b hH (fundamentalGroupMap F K _ _ hG hH f x) =
      fundamentalGroupMap L M _ _ (connectedReductiveFieldExtensionStatement F L G hG)
        (connectedReductiveFieldExtensionStatement F L H hH) (atCompletion v f)
        (fundamentalCompletion ιF v a hG x) := by
  simp only [fundamentalCompletion, LinearEquiv.trans_apply, fundamentalGroupMap]
  rw [changePresentation_map K _ _ a b, completionAtChoice_map ιF v a b f e he,
    changePresentation_map]

/-- Present the two fundamental groups using maximal tori compatible
with the given map. -/
structure CompatibleChoices (f : G ⟶ H) where
  source : Choice F G
  target : Choice F H
  torusMap : source.torus ⟶ target.torus
  comm : source.inclusion ≫ f = CommGroupScheme.groupHom torusMap ≫ target.inclusion

omit [NumberField F] in
theorem compatibleChoices_nonempty (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) : Nonempty (CompatibleChoices f) := by
  let s := chosenChoice F G hG
  obtain ⟨t, e, he⟩ := s.exists_torusFactorization (chosenChoice F H hH) f
  exact ⟨⟨s, t, e, he⟩⟩

end Langlands.Endoscopy.Rigid.Global
