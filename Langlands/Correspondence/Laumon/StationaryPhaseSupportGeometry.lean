import Langlands.Correspondence.Laumon.StationaryPhase
import Langlands.Correspondence.Laumon.LocalTermsBounds
import Langlands.Correspondence.Laumon.NearbyStalkInertia
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth

/-!
# The finite closed support at Fourier infinity

The special fibre of the Fourier chart is a projective line over the strict residue field.
The complement of the pullback of a nonempty source open is a finite family of closed points.
As the strict residue field is algebraically closed, the corresponding rational point maps are
exactly the points indexing the stationary-phase stalk product.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "P" => Spec (CommRingCat.of (strictResidueRing k))
local notation "A" => Over.left (fourierLine k)
local notation "p" => infiniteFourierProjection k
local notation "b" => infiniteFourierTargetTrait k
local notation "ι" => endStrictRingHom k
local notation "f" => fourierTraitProjection p b
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing k)))
local notation "Dₛ" => fourierChartSpecial p b

/-- The structure map from the special fibre at Fourier infinity to the strict residue point. -/
abbrev infiniteFourierSpecialStructure : Dₛ ⟶ P :=
  pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k)

private abbrev targetSpecialStructure : strictChartSpecial ι f₀ ⟶ P :=
  pullback.snd (strictChartStructure ι f₀) (strictTraitSpecialPoint k)

private theorem targetPoint_comp_targetSpecialStructure :
    finiteFourierTargetPoint k ≫ targetSpecialStructure k = 𝟙 P := by
  exact pullback.lift_snd _ _ _

/-- The special point of the strict identity chart is an isomorphism. -/
theorem isIso_finiteFourierTargetPoint : IsIso (finiteFourierTargetPoint k) := by
  have : IsIso (strictChartStructure ι f₀) := inferInstanceAs (IsIso (pullback.snd f₀ _))
  have : IsIso (targetSpecialStructure k) := inferInstanceAs
    (IsIso (pullback.snd (strictChartStructure ι f₀) (strictTraitSpecialPoint k)))
  exact IsIso.of_isIso_fac_right (hh := IsIso.id _) (targetPoint_comp_targetSpecialStructure k)

private theorem chartSpecialMap_comp_targetSpecialStructure :
    infiniteFourierChartSpecialMap k ≫ targetSpecialStructure k = infiniteFourierSpecialStructure k := by
  simp only [infiniteFourierChartSpecialMap, strictChartSpecialMap, targetSpecialStructure,
    pullback.map, pullback.lift_snd, Category.comp_id, infiniteFourierSpecialStructure]

private theorem point_comp_chartSpecialMap_iff (x : P ⟶ Dₛ) :
    x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k ↔
      x ≫ infiniteFourierSpecialStructure k = 𝟙 P := by
  have : IsIso (finiteFourierTargetPoint k) := isIso_finiteFourierTargetPoint k
  have : IsIso (targetSpecialStructure k) := IsIso.of_isIso_fac_left (hh := IsIso.id _)
    (targetPoint_comp_targetSpecialStructure k)
  rw [← cancel_mono (targetSpecialStructure k), Category.assoc,
    chartSpecialMap_comp_targetSpecialStructure, targetPoint_comp_targetSpecialStructure]

private abbrev specialBaseMap : P ⟶ Spec (.of k) :=
  strictTraitSpecialPoint k ≫ fourierStrictTargetMap b ≫ (fourierDualCompletion k).hom

/-- The special fibre `D × s̄` of the chart at `∞'` is the base change of `D = ℙ¹_k` along the
geometric point `s̄ → Spec k`. -/
theorem isPullback_infiniteFourierSpecialToSource :
    IsPullback (infiniteFourierSpecialToSource k) (infiniteFourierSpecialStructure k)
      (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k))
      (strictTraitSpecialPoint k ≫ fourierStrictTargetMap b ≫ (fourierDualCompletion k).hom) := by
  have h := (IsPullback.of_hasPullback (strictChartStructure ι f) (strictTraitSpecialPoint k))
    |>.paste_horiz (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ι)))
    |>.paste_horiz (IsPullback.of_hasPullback p b)
    |>.paste_horiz (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom)
  simpa only [infiniteFourierSpecialToSource, fourierChartSpecialToArithmetic,
    fourierStrictSourceMap, fourierStrictTargetMap, traitNearbyModel,
    NearbyCyclesModel.galoisLayer, strictChartModel, strictChartProjection,
    infiniteFourierSpecialStructure, Category.assoc] using h

private theorem isProper_infiniteFourierSpecialStructure :
    IsProper (infiniteFourierSpecialStructure k) :=
  MorphismProperty.of_isPullback (isPullback_infiniteFourierSpecialToSource k) inferInstance

private theorem smooth_infiniteFourierSpecialStructure :
    SmoothOfRelativeDimension 1 (infiniteFourierSpecialStructure k) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
    (isPullback_infiniteFourierSpecialToSource k) inferInstance

private theorem isIntegral_infiniteFourierSpecial : IsIntegral Dₛ := by
  let := (isField_strictResidueRing (k := k)).toField
  let e := (isPullback_infiniteFourierSpecialToSource k).isoIsPullback _ _
    (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (specialBaseMap k))
  have : Nonempty Dₛ := ⟨infiniteFourierInfinityStrictPoint k
    (IsLocalRing.closedPoint (strictResidueRing k))⟩
  exact isIntegral_of_isOpenImmersion e.hom

private theorem surjective_infiniteFourierSpecialToSource :
    Surjective (infiniteFourierSpecialToSource k) := by
  let := (isField_strictResidueRing (k := k)).toField
  have : Surjective (specialBaseMap k) := ⟨fun q ↦
    ⟨IsLocalRing.closedPoint (strictResidueRing k), Subsingleton.elim _ q⟩⟩
  exact MorphismProperty.of_isPullback (isPullback_infiniteFourierSpecialToSource k).flip
    (inferInstance : Surjective (specialBaseMap k))

/-- A nonempty source open pulls back to a nonempty special-fibre open. -/
theorem nonempty_infiniteFourierLisseSpecialOpen {U : Scheme.Opens A} (hU : Nonempty U) :
    Nonempty (infiniteFourierLisseSpecialOpen k U) := by
  obtain ⟨y⟩ := hU
  have := surjective_infiniteFourierSpecialToSource k
  obtain ⟨z, hz⟩ := (infiniteFourierSpecialToSource k).surjective ((U.ι ≫ (fourierDualChart k).left) y)
  exact ⟨⟨z, y, hz.symm⟩⟩

private theorem finite_infiniteFourierSpecial_compl {U : Scheme.Opens A} (hU : Nonempty U) :
    ((infiniteFourierLisseSpecialOpen k U : Set Dₛ)ᶜ).Finite := by
  let := (isField_strictResidueRing (k := k)).toField
  let C := Over.mk (infiniteFourierSpecialStructure k)
  have : IsProper C.hom := isProper_infiniteFourierSpecialStructure k
  have : SmoothOfRelativeDimension 1 C.hom := smooth_infiniteFourierSpecialStructure k
  have : IsIntegral C.left := isIntegral_infiniteFourierSpecial k
  have := nonempty_infiniteFourierLisseSpecialOpen k hU
  exact finite_compl_of_smoothOfRelativeDimension_one C (infiniteFourierLisseSpecialOpen k U)

private theorem isClosed_singleton_of_mem_finite_isClosed {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {C : Set X} (hC : IsClosed C) (hfin : C.Finite) {x : X} (hx : x ∈ C) :
    IsClosed ({x} : Set X) := by
  have hclosed : IsClosed (C ∩ closedPoints X) := by
    have heq : C ∩ closedPoints X = ⋃ z ∈ C ∩ closedPoints X, ({z} : Set X) := by
      ext z
      simp
    rw [heq]
    exact (hfin.subset Set.inter_subset_left).isClosed_biUnion (fun _ hz ↦ hz.2)
  have heq := (closure_inter_closedPoints hC).symm.trans hclosed.closure_eq
  exact (heq ▸ hx).2

section Points

local instance residueField : Field (strictResidueRing k) :=
  (isField_strictResidueRing (k := k)).toField

variable [Finite k]

local instance residueAlgClosed : IsAlgClosed (strictResidueRing k) :=
  letI := isAlgClosed_endConstants k
  IsAlgClosed.of_ringEquiv (endConstants k) _ (strictConstantsResidueEquiv k)

omit [Finite k] in
private theorem isClosed_infiniteFourierSpecial_compl_point {U : Scheme.Opens A} (hU : Nonempty U)
    {z : Dₛ} (hz : z ∉ infiniteFourierLisseSpecialOpen k U) : IsClosed ({z} : Set Dₛ) := by
  have := isProper_infiniteFourierSpecialStructure k
  have := subsingleton_strictResidueSpec k
  have : DiscreteTopology ↥P := Subsingleton.discreteTopology
  have hP : closedPoints ↥P = Set.univ := Set.eq_univ_of_forall fun z ↦ isClosed_discrete {z}
  have : JacobsonSpace ↥P := ⟨fun hZ ↦ by rw [hP, Set.inter_univ, hZ.closure_eq]⟩
  have : JacobsonSpace Dₛ := LocallyOfFiniteType.jacobsonSpace (infiniteFourierSpecialStructure k)
  exact isClosed_singleton_of_mem_finite_isClosed
    (infiniteFourierLisseSpecialOpen k U).isOpen.isClosed_compl
    (finite_infiniteFourierSpecial_compl k hU) hz

private theorem specialPoint_ext {x x' : P ⟶ Dₛ}
    (hx : x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k)
    (hx' : x' ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k)
    (h : x (IsLocalRing.closedPoint (strictResidueRing k)) =
      x' (IsLocalRing.closedPoint (strictResidueRing k))) : x = x' := by
  have := isProper_infiniteFourierSpecialStructure k
  exact ext_of_apply_closedPoint_eq (infiniteFourierSpecialStructure k)
    ((point_comp_chartSpecialMap_iff k x).1 hx) ((point_comp_chartSpecialMap_iff k x').1 hx') h

/-- On a nonempty lisse open's complement, the indexing points are in bijection with the
underlying closed points. -/
def infiniteFourierSingularPointsEquiv (U : Scheme.Opens A) (hU : Nonempty U) :
    infiniteFourierSingularPoints k U ≃ ↥((infiniteFourierLisseSpecialOpen k U : Set Dₛ)ᶜ) := by
  letI := isProper_infiniteFourierSpecialStructure k
  let s := infiniteFourierSpecialStructure k
  let algPoint := fun (z : ↥((infiniteFourierLisseSpecialOpen k U : Set Dₛ)ᶜ)) ↦
    pointOfClosedPoint s z.1 (isClosed_infiniteFourierSpecial_compl_point k hU z.2)
  refine Equiv.ofBijective (fun x ↦ ⟨x.1 (IsLocalRing.closedPoint (strictResidueRing k)), x.2.2 _⟩)
    ⟨?_, ?_⟩
  · intro x x' h
    exact Subtype.ext (specialPoint_ext k x.2.1 x'.2.1 (congrArg Subtype.val h))
  · intro z
    let x := algPoint z
    have hcomp : x ≫ s = 𝟙 P := pointOfClosedPoint_comp _ _ _
    have hx : ∀ y : P, x y = z.1 := fun y ↦ pointOfClosedPoint_apply _ _ _ y
    refine ⟨⟨x, (point_comp_chartSpecialMap_iff k x).2 hcomp, fun y ↦ ?_⟩, ?_⟩
    · rw [hx y]
      exact z.2
    · exact Subtype.ext (hx _)

private theorem pairwise_disjoint_singularPointRanges (U : Scheme.Opens A) :
    Pairwise fun a a' : infiniteFourierSingularPoints k U ↦
      Disjoint (Set.range a.1.base) (Set.range a'.1.base) := by
  intro a a' haa'
  apply Set.disjoint_left.2
  rintro z ⟨y, hy⟩ ⟨y', hy'⟩
  have := subsingleton_strictResidueSpec k
  let c := IsLocalRing.closedPoint (strictResidueRing k)
  have h₁ : a.1 y = a.1 c := congrArg (fun q : P ↦ a.1 q) (Subsingleton.elim y c)
  have h₂ : a'.1 y' = a'.1 c := congrArg (fun q : P ↦ a'.1 q) (Subsingleton.elim y' c)
  exact haa' (Subtype.ext (specialPoint_ext k a.2.1 a'.2.1
    (h₁.symm.trans (hy.trans (hy'.symm.trans h₂)))))

omit [Finite k] in
private theorem disjoint_specialOpen_singularPointRange {U : Scheme.Opens A}
    (a : infiniteFourierSingularPoints k U) :
    Disjoint (Set.range (infiniteFourierLisseSpecialOpen k U).ι.base) (Set.range a.1.base) := by
  rw [Scheme.Opens.range_ι]
  apply Set.disjoint_left.2
  rintro _ hz ⟨y, rfl⟩
  exact a.2.2 y hz

private theorem specialOpen_singularPointRanges_cover (U : Scheme.Opens A) (hU : Nonempty U)
    (z : Dₛ) :
    z ∈ Set.range (infiniteFourierLisseSpecialOpen k U).ι.base ∨
      ∃ a : infiniteFourierSingularPoints k U, z ∈ Set.range a.1.base := by
  have h := Scheme.Opens.range_ι (infiniteFourierLisseSpecialOpen k U)
  by_cases hz : z ∈ infiniteFourierLisseSpecialOpen k U
  · exact Or.inl (h.symm ▸ hz)
  · obtain ⟨a, ha⟩ := (infiniteFourierSingularPointsEquiv k U hU).surjective ⟨z, hz⟩
    exact Or.inr ⟨a, IsLocalRing.closedPoint (strictResidueRing k), congrArg Subtype.val ha⟩

omit [Finite k] in
private theorem quasiCompact_infiniteFourierLisseSpecialOpen (U : Scheme.Opens A) :
    QuasiCompact (infiniteFourierLisseSpecialOpen k U).ι := by
  have := isProper_infiniteFourierSpecialStructure k
  have : IsLocallyNoetherian Dₛ :=
    LocallyOfFiniteType.isLocallyNoetherian (infiniteFourierSpecialStructure k)
  have : CompactSpace Dₛ := QuasiCompact.compactSpace_of_compactSpace (infiniteFourierSpecialStructure k)
  have : IsNoetherian Dₛ := {}
  exact ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩

/-- The point maps over the strict target point exhaust the complement of the special-fibre
open, with finite index and pairwise disjoint closed images. -/
def HasFiniteInfiniteFourierSupport (U : Scheme.Opens A) : Prop :=
    let j := (infiniteFourierLisseSpecialOpen k U).ι
    let I := infiniteFourierSingularPoints k U
    Finite I ∧ QuasiCompact j ∧ IsIso (finiteFourierTargetPoint k) ∧
      (∀ a : I, IsClosedImmersion a.1) ∧
      (Pairwise fun a a' : I ↦ Disjoint (Set.range a.1.base) (Set.range a'.1.base)) ∧
      (∀ a : I, Disjoint (Set.range j.base) (Set.range a.1.base)) ∧
      ∀ z, z ∈ Set.range j.base ∨ ∃ a : I, z ∈ Set.range a.1.base

/-- A nonempty source open gives the finite closed support geometry at Fourier infinity. -/
theorem infiniteFourierSupportGeometry (U : Scheme.Opens A) (hU : Nonempty U) :
    HasFiniteInfiniteFourierSupport k U := by
  let e := infiniteFourierSingularPointsEquiv k U hU
  have := (finite_infiniteFourierSpecial_compl k hU).to_subtype
  have := subsingleton_strictResidueSpec k
  refine ⟨Finite.of_injective e e.injective, quasiCompact_infiniteFourierLisseSpecialOpen k U,
    isIso_finiteFourierTargetPoint k, ?_, pairwise_disjoint_singularPointRanges k U,
    disjoint_specialOpen_singularPointRange k, specialOpen_singularPointRanges_cover k U hU⟩
  intro a
  exact isClosedImmersion_of_comp_eq_id (infiniteFourierSpecialStructure k) a.1
    ((point_comp_chartSpecialMap_iff k a.1).1 a.2.1)

end Points

/-- The finite closed support geometry holds on the special fibre over every finite field. -/
def InfiniteFourierSupportGeometryStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (U : Scheme.Opens (fourierLine k).left),
    Nonempty U → HasFiniteInfiniteFourierSupport k U

theorem infiniteFourierSupportGeometryTheorem : InfiniteFourierSupportGeometryStatement.{u} := by
  intro k _ _ U hU
  exact infiniteFourierSupportGeometry k U hU

end Langlands.Henniart.Laumon
