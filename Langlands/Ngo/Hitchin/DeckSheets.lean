import Langlands.Ngo.Hitchin.FramedRefinement
import Langlands.Ngo.Hitchin.NormalizedAction

/-! # Translates of a sheet on the regular locus -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
universe u v w e

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {G : Type v} [Group G] {Y Z : Scheme.{u}} {p : Z ⟶ Y}
  (σ : G →* Aut (Over.mk p)) {V : Over Y} {l : V.left ⟶ Z} (hl : l ≫ p = V.hom)

namespace MarkedModification

/-- The sheet indexed by `g` evaluates a translated function at the lift.
The inverse on the argument corresponds to the left action on functions. -/
def deckSheet (g : G) : V.left ⟶ ((Over.pullback p).obj V).left :=
  sheet (l := l ≫ (σ g⁻¹).asIso.hom.left) (by
    rw [Category.assoc, show (σ g⁻¹).asIso.hom.left ≫ p = p from Over.w _, hl])

@[reassoc] theorem deckSheet_fst (g : G) :
    deckSheet σ hl g ≫ pullback.fst V.hom p = 𝟙 _ := sheet_fst _

@[reassoc] theorem deckSheet_snd (g : G) :
    deckSheet σ hl g ≫ pullback.snd V.hom p = l ≫ (σ g⁻¹).asIso.hom.left := sheet_snd _

@[simp] theorem deckSheet_one : deckSheet σ hl 1 = sheet hl := by
  apply pullback.hom_ext
  · rw [deckSheet_fst, sheet_fst]
  · rw [deckSheet_snd, sheet_snd, inv_one, map_one, Aut.one_asIso, Iso.refl_hom]
    exact Category.comp_id _

/-- Translating the lift on a test commutes with restriction of the test. -/
@[reassoc] theorem deckSheet_restrict {U : Over Y} (f : U ⟶ V) (g : G) :
    deckSheet σ (V := U) (l := f.left ≫ l) (by rw [Category.assoc, hl, Over.w]) g ≫
      ((Over.pullback p).map f).left = f.left ≫ deckSheet σ hl g := by
  apply pullback.hom_ext
  · rw [Category.assoc, (RelativeIdentityComponent.overPullback_isPullback p f).w, deckSheet_fst_assoc,
      Category.assoc, deckSheet_fst, Category.comp_id]
  · rw [Category.assoc, show ((Over.pullback p).map f).left ≫ pullback.snd V.hom p =
      pullback.snd U.hom p from Over.w ((Over.pullback p).map f), deckSheet_snd,
      Category.assoc, Category.assoc, deckSheet_snd]

/-- Geometric freeness on the image of the lift separates the translates
from the identity sheet, even on non-geometric underlying points. -/
theorem deckSheet_disjoint
    (hfree : ∀ (K : Type u) [Field K] [IsAlgClosed K] (c : Spec (.of K) ⟶ V.left) (g : G),
      (c ≫ l) ≫ (σ g).asIso.hom.left = c ≫ l → g = 1)
    (g : G) (hg : g ≠ 1) :
    Disjoint (Set.range (deckSheet σ hl g)) (Set.range (deckSheet σ hl 1)) := by
  rw [deckSheet_one]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  let W := pullback (deckSheet σ hl g) (sheet hl)
  obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
  let K := AlgebraicClosure (W.residueField w)
  let c := Spec.map (CommRingCat.ofHom (algebraMap (W.residueField w) K)) ≫ W.fromSpecResidueField w
  let a := c ≫ pullback.fst (deckSheet σ hl g) (sheet hl)
  let b := c ≫ pullback.snd (deckSheet σ hl g) (sheet hl)
  have he : a ≫ deckSheet σ hl g = b ≫ sheet hl := by
    simp only [a, b, Category.assoc, pullback.condition]
  have hab := congrArg (fun f => f ≫ pullback.fst V.hom p) he
  simp only [Category.assoc, deckSheet_fst, sheet_fst, Category.comp_id] at hab
  apply hg
  apply inv_eq_one.mp
  apply hfree K a g⁻¹
  have h := congrArg (fun f => f ≫ pullback.snd V.hom p) he
  simpa only [Category.assoc, deckSheet_snd, sheet_snd, hab] using h

end MarkedModification

section Split

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A}
  {W : Type w} [Group W] {Θ : Type e} [Group Θ] {φ : Θ →* MulAut W}
  {H : GroupScheme X.left} (F : DeckSections P H φ)
  (α : SchemeAction H T) (hπ : α.IsInvariant π)
  (ι : G →* SemidirectProduct W Θ φ) (hι : Function.Injective ι)
  {ν : Z ⟶ (splitCameralCover X P π a).left}
  (τ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (hτ : ∀ g, (τ g).asIso.hom.left ≫ ν = ν ≫ (splitCameralAction X a π F α hπ (ι g)).asIso.hom.left)

include hι hτ in
/-- The action induced by a subgroup of the split deck group is free on
geometric points over the regular open. -/
theorem split_deck_free (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
    (K : Type u) [Field K] [IsAlgClosed K] (c : Spec (.of K) ⟶ Z)
    (hc : Set.range (c ≫ ν ≫ (splitCameralCover X P π a).hom) ⊆ (regularOpen X rs a : Set _))
    (g : G) (hg : c ≫ (τ g).asIso.hom.left = c) : g = 1 := by
  have hu := MarkedSplitCameralProof.split_torsor X rs a π F α hπ hα hF K (c ≫ ν) (c ≫ ν) rfl
    (by rwa [Category.assoc])
  apply hι
  apply hu.unique
  · rw [Category.assoc, ← hτ, ← Category.assoc, hg]
  · rw [map_one, map_one, Aut.one_asIso, Iso.refl_hom]
    exact (Category.comp_id _).symm

open MarkedModification

include hι hτ in
theorem split_deckSheet_disjoint (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
    {V : Over (family X A).left} (E : RegularTorusFrame rs π P ((Over.map a.left).obj V))
    {l : V.left ⟶ Z} (hl : l ≫ ν ≫ (splitCameralCover X P π a).hom = V.hom)
    (g : G) (hg : g ≠ 1) :
    Disjoint (Set.range (deckSheet τ hl g)) (Set.range (deckSheet τ hl 1)) := by
  apply deckSheet_disjoint τ hl _ g hg
  intro K _ _ c k hk
  apply split_deck_free F α hπ ι hι τ hτ hα hF K (c ≫ l) _ k hk
  rw [Category.assoc, hl]
  rintro _ ⟨s, rfl⟩
  exact E.regular ⟨c s, rfl⟩

end Split
end Langlands.Ngo.Hitchin
