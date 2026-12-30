import Langlands.Endoscopy.Rigid.Global.TorusDiagonal
import Langlands.Endoscopy.Rigid.Global.Enlargement

/-! # Descent of a common character from the local plus tori -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData Multiplicative
open scoped _root_.CategoryTheory.MonObj

universe u t

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  (hι : CoversQuotients ιF)

local notation "K" => AlgebraicClosure F
local notation "P" => absoluteSystem ιF

include hι in
/-- For an action through a finite quotient the local augmentation subgroups
at the chosen lifts generate the global one. -/
theorem iSup_augmentationAt {Y : Type t} [AddCommGroup Y]
    (C : CocharacterData Gal(K/F) Y) {i : Index F} (hi : i.Splits C) :
    (⨆ v, C.augmentationAt ((P).dot v)) = C.fullAugmentation := by
  refine le_antisymm (iSup_le fun v => C.augmentationAt_le_full _) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, y, hy, rfl⟩
  obtain ⟨v, τ, hτ⟩ := hι i (i.quotient σ)
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective τ
  rw [hi σ (decomp ιF v d) hτ.symm]
  apply (le_iSup (fun w => C.augmentationAt ((P).dot w)) v)
  exact Submodule.subset_span ⟨_, y, (absoluteSystem_stabilizer ιF v _).mpr ⟨d, rfl⟩, hy, rfl⟩

variable (ιF) {X : TorusObject F} (hX : IsTorusPair X) (v : Place F)

local notation "M" => AlgebraicClosure (Completion v)
local notation "e" => completionLattice ιF v hX.global.isTorus_bar

/-- Evaluate a local plus point on the full global geometric lattice. -/
def torusPlaceCoordinates (s : TorusDualPlus («K» := M) (completedPair X v)) :
    Multiplicative (Ylat F K X.Sbar) →* ℂˣ :=
  s.comp (((augmentationImage («K» := M) (completedPair X v).q).mkQ.comp
    (e).toLinearMap).toAddMonoidHom.toMultiplicative)

theorem torusPlaceCoordinates_apply (s : TorusDualPlus («K» := M) (completedPair X v))
    (x : Ylat F K X.Sbar) :
    torusPlaceCoordinates ιF hX v s (ofAdd x) =
      s (ofAdd (YbarPlus.mk (completedPair X v).q (e x))) := rfl

theorem torusPlaceCoordinates_injective : Function.Injective (torusPlaceCoordinates ιF hX v) := by
  intro s t he
  apply MonoidHom.ext
  intro m
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ m.toAdd
  obtain ⟨x, rfl⟩ := (e).surjective y
  change s (ofAdd m.toAdd) = t (ofAdd m.toAdd)
  rw [← hy]
  exact DFunLike.congr_fun he (ofAdd x)

theorem torusPlaceCoordinates_diagonal (s : TorusDualPlus («K» := K) X) (x : Ylat F K X.Sbar) :
    torusPlaceCoordinates ιF hX v (torusDiagonal ιF hX v s) (ofAdd x) =
      s (ofAdd (YbarPlus.mk X.q x)) := torusDiagonal_mk ιF hX v s x

variable {ιF} (χ : Multiplicative (Ylat F (AlgebraicClosure F) X.Sbar) →* ℂˣ)

include hι in
/-- If a fixed geometric point belongs to each local plus group in these
coordinates, it comes from exactly one global plus point. -/
theorem existsUnique_torusPlus
    (hχ : ∀ w : Place F, ∃ s, torusPlaceCoordinates ιF hX w s = χ) :
    ∃! s : TorusDualPlus («K» := K) X,
      ∀ x : Ylat F K X.Sbar, s (ofAdd (YbarPlus.mk X.q x)) = χ (ofAdd x) := by
  obtain ⟨i, hi⟩ := exists_splitting_index X.q hX.global.isTorus_bar
  let l := (MonoidHom.toAdditiveRight χ).toIntLinearMap
  have hk : augmentationImage («K» := K) X.q ≤ LinearMap.ker l := by
    rw [← torusCoefficients_full, ← iSup_augmentationAt hι _ hi]
    apply iSup_le
    intro v
    obtain ⟨s, hs⟩ := hχ v
    intro x hx
    have he : YbarPlus.mk (completedPair X v).q
        (completionLattice ιF v hX.global.isTorus_bar x) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [← show _ = augmentationImage («K» := AlgebraicClosure (Completion v))
        (completedPair X v).q from completionLattice_augmentation ιF v X.q
          hX.global.isTorus hX.global.isTorus_bar]
      exact ⟨x, hx, rfl⟩
    change Additive.ofMul (χ (ofAdd x)) = 0
    rw [← hs, torusPlaceCoordinates_apply, he, ofAdd_zero, map_one]
    rfl
  let s : TorusDualPlus («K» := K) X :=
    MonoidHom.toAdditiveRight.symm ((augmentationImage X.q).liftQ l hk).toAddMonoidHom
  refine ⟨s, fun _ => rfl, ?_⟩
  intro t ht
  apply MonoidHom.ext
  intro m
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ m.toAdd
  change t (ofAdd m.toAdd) = s (ofAdd m.toAdd)
  rw [← hx]
  exact ht x

include hι in
/-- The image of the diagonal consists of families with a common point
on the full geometric lattice. -/
theorem torusDiagonal_iff
    (s : ∀ w : Place F, TorusDualPlus («K» := AlgebraicClosure (Completion w)) (completedPair X w)) :
    (∃ r, ∀ w, torusDiagonal ιF hX w r = s w) ↔
      ∃ t, ∀ w, torusPlaceCoordinates ιF hX w (s w) = t := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.comp (augmentationImage X.q).mkQ.toAddMonoidHom.toMultiplicative, ?_⟩
    intro w
    rw [← hr w]
    exact MonoidHom.ext fun m => torusPlaceCoordinates_diagonal ιF hX w r m.toAdd
  · rintro ⟨t, ht⟩
    obtain ⟨r, hr, _⟩ := existsUnique_torusPlus hι hX t (fun w => ⟨s w, ht w⟩)
    refine ⟨r, fun w => torusPlaceCoordinates_injective ιF hX w ?_⟩
    rw [ht w]
    exact MonoidHom.ext fun m => (torusPlaceCoordinates_diagonal ιF hX w r m.toAdd).trans
      (hr m.toAdd)

end Langlands.Endoscopy.Rigid.Global
