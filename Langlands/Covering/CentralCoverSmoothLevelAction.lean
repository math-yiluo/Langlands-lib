import Langlands.Covering.CentralCoverEnvelopingAction
import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances

/-! # The enveloping algebra on smooth functions of a fixed covering level -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (L : Subgroup E)

local notation "S" => InfinitePlotSmoothFunctions F G

/-- Continuous functions with smooth archimedean slices and a specified right finite level. -/
def coverSmoothLevel : Submodule ℂ (E → ℂ) where
  carrier := {f | Continuous f ∧ (∀ x : E, ∃ s : S, IsArchimedeanSlice π f x s.val) ∧
    IsRightInvariantUnder L f}
  zero_mem' := ⟨continuous_const, fun _ => ⟨0, Filter.Eventually.of_forall fun _ _ _ => rfl⟩,
    fun _ _ _ => rfl⟩
  add_mem' {f g} hf hg := by
    refine ⟨hf.1.add hg.1, fun x => ?_, fun l hl x => ?_⟩
    · obtain ⟨s, hs⟩ := hf.2.1 x
      obtain ⟨t, ht⟩ := hg.2.1 x
      exact ⟨s + t, hs.add ht⟩
    · simp only [Pi.add_apply, hf.2.2 l hl, hg.2.2 l hl]
  smul_mem' c f hf := by
    refine ⟨continuous_const.mul hf.1, fun x => ?_, fun l hl x => ?_⟩
    · obtain ⟨s, hs⟩ := hf.2.1 x
      exact ⟨c • s, hs.smul c⟩
    · simp only [Pi.smul_apply, hf.2.2 l hl]

variable {π L}

theorem isSmoothFunction_of_coverSmoothLevel (hL : IsFiniteLevelSubgroup π L)
    (f : coverSmoothLevel π L) : IsSmoothFunction π f.val :=
  ⟨f.property.1, f.property.2.1, L, hL, f.property.2.2⟩

/-- Left translation preserves every right level and the archimedean slice condition. -/
def coverSmoothLevelLeftTranslation (y : E) : Module.End ℂ (coverSmoothLevel π L) where
  toFun f := ⟨fun x => f.val (y * x), f.property.1.comp (continuous_const.mul continuous_id),
    fun x => by
      obtain ⟨s, hs⟩ := f.property.2.1 (y * x)
      refine ⟨s, ?_⟩
      filter_upwards [hs] with z hz a ha
      simpa only [mul_assoc] using hz a ha,
    fun l hl x => by
      change f.val (y * (x * l)) = f.val (y * x)
      rw [← mul_assoc, f.property.2.2 l hl]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hπ : IsFiniteCentralCovering π) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (hL : IsFiniteLevelSubgroup π L)

local notation "B" => coverSmoothLevel π L
local notation "A" => AdelicEnvelopingAlgebra F G hsmooth
local notation "act" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "sm" => isSmoothFunction_of_coverSmoothLevel hL

private def coverSmoothLevelEnvelopingEnd (a : A) : Module.End ℂ B where
  toFun f := ⟨coverEnvelopingValue hcalc (sm f) a, by
    have h := coverEnvelopingValue_smooth hcalc hπ (sm f) a
    exact ⟨h.1, h.2.1, coverEnvelopingValue_rightInvariant hcalc hπ (sm f) a hL f.property.2.2⟩⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    obtain ⟨s, hs⟩ := (sm f).2.1 x
    obtain ⟨t, ht⟩ := (sm g).2.1 x
    have hsum : IsArchimedeanSlice π (f + g : B).val x (s + t : S).val := hs.add ht
    change coverEnvelopingValue hcalc (sm (f + g)) a x =
      coverEnvelopingValue hcalc (sm f) a x + coverEnvelopingValue hcalc (sm g) a x
    rw [coverEnvelopingValue_of_slice hcalc hπ _ _ hsum,
      coverEnvelopingValue_of_slice hcalc hπ _ _ hs, coverEnvelopingValue_of_slice hcalc hπ _ _ ht,
      map_add]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    obtain ⟨s, hs⟩ := (sm f).2.1 x
    have hscalar : IsArchimedeanSlice π (c • f : B).val x (c • s : S).val := hs.smul c
    change coverEnvelopingValue hcalc (sm (c • f)) a x =
      c • coverEnvelopingValue hcalc (sm f) a x
    rw [coverEnvelopingValue_of_slice hcalc hπ _ _ hscalar,
      coverEnvelopingValue_of_slice hcalc hπ _ _ hs, map_smul]
    rfl

/-- The pointwise slice action is an algebra action on the fixed-level space. -/
def coverSmoothLevelEnvelopingAction : A →ₐ[ℂ] Module.End ℂ B where
  toFun := coverSmoothLevelEnvelopingEnd hπ hsmooth hcalc hL
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    obtain ⟨s, hs⟩ := (sm f).2.1 x
    change coverEnvelopingValue hcalc (sm f) 1 x = f.val x
    rw [coverEnvelopingValue_of_slice hcalc hπ _ _ hs, map_one, Module.End.one_apply]
    exact hs.apply_one
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact coverEnvelopingValue_mul hcalc hπ (sm f) a b
  map_zero' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    obtain ⟨s, hs⟩ := (sm f).2.1 x
    change coverEnvelopingValue hcalc (sm f) 0 x = 0
    rw [coverEnvelopingValue_of_slice hcalc hπ _ _ hs, map_zero]
    rfl
  map_add' a b := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    obtain ⟨s, hs⟩ := (sm f).2.1 x
    change coverEnvelopingValue hcalc (sm f) (a + b) x =
      coverEnvelopingValue hcalc (sm f) a x + coverEnvelopingValue hcalc (sm f) b x
    simp only [coverEnvelopingValue_of_slice hcalc hπ _ _ hs, map_add, LinearMap.add_apply]
    rfl
  commutes' c := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    obtain ⟨s, hs⟩ := (sm f).2.1 x
    change coverEnvelopingValue hcalc (sm f) (algebraMap ℂ A c) x = c • f.val x
    rw [coverEnvelopingValue_of_slice hcalc hπ _ _ hs, AlgHom.commutes, Module.algebraMap_end_apply]
    change c • s.val 1 = c • f.val x
    rw [hs.apply_one]

@[simp]
theorem coverSmoothLevelEnvelopingAction_apply (a : A) (f : B) (x : E) :
    (coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL a f).val x =
      coverEnvelopingValue hcalc (sm f) a x := rfl

/-- The operators commute with left translation on the covering. -/
theorem coverSmoothLevelEnvelopingAction_leftTranslation (a : A) (f : B) (y : E) :
    coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL a (coverSmoothLevelLeftTranslation y f) =
      coverSmoothLevelLeftTranslation y (coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL a f) := by
  apply Subtype.ext
  funext x
  obtain ⟨s, hs⟩ := (sm f).2.1 (y * x)
  have htrans : IsArchimedeanSlice π (coverSmoothLevelLeftTranslation y f).val x s.val := by
    filter_upwards [hs] with z hz g hg
    change f.val (y * (x * z)) = s.val g
    simpa only [mul_assoc] using hz g hg
  change coverEnvelopingValue hcalc (sm (coverSmoothLevelLeftTranslation y f)) a x =
    coverEnvelopingValue hcalc (sm f) a (y * x)
  rw [coverEnvelopingValue_of_slice hcalc hπ _ _ htrans, coverEnvelopingValue_of_slice hcalc hπ _ _ hs]

/-- The fixed-level action realizes the pointwise enveloping derivatives and
intertwines all left translations. -/
def CoverSmoothLevelActionStatement : Prop :=
  have := hπ
  ∃ D : A →ₐ[ℂ] Module.End ℂ B,
    (∀ a f x, (D a f).val x = coverEnvelopingValue hcalc (sm f) a x) ∧
    ∀ a f y, D a (coverSmoothLevelLeftTranslation y f) = coverSmoothLevelLeftTranslation y (D a f)

theorem coverSmoothLevelAction : CoverSmoothLevelActionStatement hπ hsmooth hcalc hL :=
  ⟨coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL,
    coverSmoothLevelEnvelopingAction_apply hπ hsmooth hcalc hL,
    coverSmoothLevelEnvelopingAction_leftTranslation hπ hsmooth hcalc hL⟩

end Langlands.Covering.CentralCover
