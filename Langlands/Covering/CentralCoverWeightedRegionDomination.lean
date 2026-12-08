import Langlands.Covering.CentralCoverWeightedSiegelMeasure
import Langlands.Global.AdelicGroupPolish

/-! # Domination of weighted measures on the covering rational quotient -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology
open scoped BigOperators CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Covering.CentralCover

open Langlands.Global AdelicGroupPoints LeftCosetSpace WeightedSiegel

private theorem measurable_of_comp_localHomeomorph {X Y Z : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [LindelofSpace Y]
    [MeasurableSpace Z] {p : X → Y} (hp : IsLocalHomeomorph p) (hps : Function.Surjective p)
    {f : Y → Z} (hf : Measurable (f ∘ p)) : Measurable f := by
  choose e he hpe using hp
  have hcov : univ ⊆ ⋃ x : X, (e x).target := by
    intro y _
    obtain ⟨x, rfl⟩ := hps y
    rw [congrFun (hpe x) x]
    exact mem_iUnion.mpr ⟨x, (e x).map_source (he x)⟩
  obtain ⟨I, hI, hIc⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (e x).target) (fun x => (e x).open_target) hcov
  intro s hs
  have hm (x : X) : MeasurableSet (f ⁻¹' s ∩ (e x).target) := by
    let g : (e x).target → X := fun y => (e x).symm y
    have hg : Continuous g := continuous_iff_continuousAt.mpr fun y =>
      ((e x).continuousAt_symm y.property).comp continuous_subtype_val.continuousAt
    have hg' : f ∘ (Subtype.val : (e x).target → Y) = (f ∘ p) ∘ g := by
      funext y
      change f y = f (p ((e x).symm y))
      rw [congrFun (hpe x) ((e x).symm y), (e x).right_inv y.property]
    have hsub := (hf.comp hg.measurable) hs
    rw [← hg', preimage_comp] at hsub
    have himage := (e x).open_target.measurableSet.subtype_image hsub
    rwa [image_preimage_eq_inter_range, Subtype.range_coe] at himage
  have hunion : f ⁻¹' s = ⋃ x ∈ I, f ⁻¹' s ∩ (e x).target := by
    refine le_antisymm (fun y hy => ?_) (iUnion₂_subset fun _ _ => inter_subset_left)
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hIc (mem_univ y))
    exact mem_iUnion₂.mpr ⟨x, hx, hy, hxy⟩
  rw [hunion]
  exact MeasurableSet.biUnion hI fun x _ => hm x

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

local instance regionDominationMeasurableSpace : MeasurableSpace E := borel E
local instance regionDominationBorelSpace : BorelSpace E := ⟨rfl⟩

local notation "X" => LeftCosetSpace σ.range
local notation "Y" => RationalQuotient F G
local notation "qE" => LeftCosetSpace.mk σ.range
local notation "qA" => LeftCosetSpace.mk (rationalSubgroup F G)
local notation "R" => rightTranslate σ.range
local notation "proj" => rationalQuotientProjection hσ

omit [IsTopologicalGroup E] in
include hπ in
/-- Measurability of a function on the linear rational quotient can be tested
after pullback to the covering rational quotient. -/
theorem measurable_of_comp_rationalQuotientProjection {Z : Type*} [MeasurableSpace Z] {f : Y → Z}
    (hf : Measurable (f ∘ proj)) : Measurable f := by
  apply measurable_from_quotient.mpr
  change Measurable (f ∘ qA)
  apply measurable_of_comp_localHomeomorph hπ.isCoveringMap.isLocalHomeomorph hπ.surjective
  exact hf.comp (measurable_mk σ.range)

omit [IsTopologicalGroup E] in
include hπ in
/-- Pushforward to the linear rational quotient reflects domination of
kernel-invariant measures on the covering quotient. -/
theorem coverQuotient_measure_le_of_map_le {ν₁ ν₀ : Measure X}
    (h₁ : ∀ k : π.ker, MeasurePreserving (R (k : E)) ν₁ ν₁)
    (h₀ : ∀ k : π.ker, MeasurePreserving (R (k : E)) ν₀ ν₀)
    (h : Measure.map proj ν₁ ≤ Measure.map proj ν₀) : ν₁ ≤ ν₀ := by
  classical
  let : Fintype π.ker := hπ.finite_ker.fintype
  have hP : Measurable proj :=
    measurable_from_quotient.mpr
      ((measurable_mk _).comp hπ.isCoveringMap.continuous.measurable)
  have hsurj : Function.Surjective proj := surjective_splitCoverProjection hσ hπ.surjective
  refine Measure.le_iff.mpr fun s hs => ?_
  let i : X → ℝ≥0∞ := s.indicator 1
  let V (x : X) := ∑ k : π.ker, i (R (k : E) x)
  have hi : Measurable i := measurable_const.indicator hs
  have hV : Measurable V := Finset.measurable_sum _ fun k _ =>
    hi.comp (h₀ k).measurable
  have hconst (x y : X) (hxy : proj x = proj y) : V x = V y := by
    obtain ⟨k, rfl⟩ := (splitCoverProjection_eq_iff hσ x y).mp hxy
    change (∑ l : π.ker, i (R (l : E) x)) = ∑ l : π.ker, i (R (l : E) (R (k : E) x))
    simp only [rightTranslate_mul, ← Subgroup.coe_mul]
    exact (Equiv.sum_comp (Equiv.mulLeft k) (fun l : π.ker => i (R (l : E) x))).symm
  let W : Y → ℝ≥0∞ := V ∘ Function.surjInv hsurj
  have hWcomp : W ∘ proj = V :=
    funext fun x => hconst _ _ (Function.rightInverse_surjInv hsurj (proj x))
  have hW : Measurable W :=
    measurable_of_comp_rationalQuotientProjection hπ hσ (hWcomp.symm ▸ hV)
  have hcalc (ν : Measure X) (hν : ∀ k : π.ker, MeasurePreserving (R (k : E)) ν ν) :
      (∫⁻ y, W y ∂Measure.map proj ν) = (Fintype.card π.ker : ℝ≥0∞) * ν s := by
    rw [lintegral_map hW hP]
    change (∫⁻ x, (W ∘ proj) x ∂ν) = _
    rw [hWcomp]
    have hiν (k : π.ker) : (∫⁻ x, i (R (k : E) x) ∂ν) = ν s :=
      ((hν k).lintegral_comp hi).trans (lintegral_indicator_one hs)
    calc
      _ = ∑ k : π.ker, ∫⁻ x, i (R (k : E) x) ∂ν :=
        lintegral_finsetSum (f := fun k : π.ker => i ∘ R (k : E)) Finset.univ
          (fun k _ => hi.comp (hν k).measurable)
      _ = _ := by simp [hiν]
  have hcmp := lintegral_mono' h (le_refl W)
  rw [hcalc ν₁ h₁, hcalc ν₀ h₀] at hcmp
  have hn : (Fintype.card π.ker : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card π.ker ≠ 0)
  have hn' : (Fintype.card π.ker : ℝ≥0∞) ≠ ∞ := by finiteness
  exact (ENNReal.mul_le_mul_iff_right hn hn').mp hcmp

variable {P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

local notation "D" =>
  fundamentalDomain (parabolicPrincipalSubgroup F p) (isDiscrete_parabolicPrincipalSubgroup F p)

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- The kernel preserves the weighted covering frame. The right translation
is a left translation and both the restriction and density are pulled back
from the base. -/
theorem measurePreserving_coverFrame_kernelRight (ell : RealCharacterDual F P → ℝ)
    (S : Set (RealCharacterDual F P)) (k : π.ker) :
    MeasurePreserving (fun x : E => x * (k : E)) (coverFrameMeasure hK hπ ell S)
      (coverFrameMeasure hK hπ ell S) := by
  let μE := coverHaarMeasure hπ
  let w := chamberDensity F p hK ell S ∘ π
  let t : E → E := fun x => x * (k : E)
  change MeasurePreserving t ((μE.restrict (π ⁻¹' D)).withDensity w)
    ((μE.restrict (π ⁻¹' D)).withDensity w)
  have ht : t = (fun x => (k : E) * x) :=
    funext (Subgroup.mem_center_iff.mp (hπ.ker_le_center k.property))
  have hπt (x : E) : π (t x) = π x := by
    change π (x * (k : E)) = π x
    rw [map_mul, MonoidHom.mem_ker.mp k.property, mul_one]
  let : μE.IsHaarMeasure := isHaarMeasure_coverHaarMeasure hπ
  have hμ : MeasurePreserving t μE μE := by
    rw [ht]
    exact measurePreserving_mul_left μE (k : E)
  have hD : MeasurableSet (π ⁻¹' D) :=
    (measurableSet_fundamentalDomain _ _).preimage hπ.isCoveringMap.continuous.measurable
  have hpre : t ⁻¹' (π ⁻¹' D) = π ⁻¹' D := by
    ext x
    simp only [mem_preimage, hπt]
  have hr := hμ.restrict_preimage hD
  rw [hpre] at hr
  have hemb : MeasurableEmbedding t := (Homeomorph.mulRight (k : E)).measurableEmbedding
  refine ⟨hμ.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hμ.measurable hs, withDensity_apply _ (hμ.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hμ.measurable hs), ← lintegral_indicator hs,
    ← hr.lintegral_comp_emb hemb (s.indicator w)]
  apply lintegral_congr
  intro x
  by_cases hx : t x ∈ s
  · rw [indicator_of_mem (show x ∈ t ⁻¹' s from hx), indicator_of_mem hx]
    exact congrArg (chamberDensity F p hK ell S) (hπt x).symm
  · rw [indicator_of_notMem (show x ∉ t ⁻¹' s from hx), indicator_of_notMem hx]

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- The kernel preserves the pushforward measure on the covering rational quotient. -/
theorem measurePreserving_coverAutomorphic_kernelRight (σ : rationalSubgroup F G →* E)
    (ell : RealCharacterDual F P → ℝ) (S : Set (RealCharacterDual F P)) (k : π.ker) :
    MeasurePreserving (rightTranslate σ.range (k : E)) (coverAutomorphicMeasure hK hπ σ ell S)
      (coverAutomorphicMeasure hK hπ σ ell S) := by
  have hq := measurable_mk σ.range
  have ht : Measurable (rightTranslate σ.range (k : E)) :=
    measurable_from_quotient.mpr (hq.comp (continuous_mul_const _).measurable)
  have hμ := measurePreserving_coverFrame_kernelRight hπ hK ell S k
  refine ⟨ht, ?_⟩
  rw [coverAutomorphicMeasure, Measure.map_map ht hq]
  change Measure.map (LeftCosetSpace.mk σ.range ∘ (fun x : E => x * (k : E))) _ = _
  rw [← Measure.map_map hq hμ.measurable, hμ.map_eq]

/-- Domination between weighted automorphic measures for Borel height regions
on the base group transfers to the covering quotient with the same constant. -/
def CoverWeightedRegionDominationStatement : Prop :=
  ∀ (ell : RealCharacterDual F P → ℝ), Continuous ell →
  ∀ (S S₀ : Set (RealCharacterDual F P)),
    @MeasurableSet _ (borel _) S → @MeasurableSet _ (borel _) S₀ →
  ∀ C : ℝ≥0∞,
    automorphicMeasure F p hK ell (domainHeight F p hK ⁻¹' S) ≤
      C • automorphicMeasure F p hK ell (domainHeight F p hK ⁻¹' S₀) →
    coverAutomorphicMeasure hK hπ σ ell S ≤ C • coverAutomorphicMeasure hK hπ σ ell S₀

include hσ in
theorem coverWeightedRegionDomination : CoverWeightedRegionDominationStatement hπ (σ := σ) hK := by
  intro ell hell S S₀ hS hS₀ C hdom
  have hP : Measurable proj :=
    measurable_from_quotient.mpr
      ((measurable_mk _).comp hπ.isCoveringMap.continuous.measurable)
  apply coverQuotient_measure_le_of_map_le hπ hσ
    (measurePreserving_coverAutomorphic_kernelRight hπ hK σ ell S)
  · intro k
    have hk := measurePreserving_coverAutomorphic_kernelRight hπ hK σ ell S₀ k
    exact ⟨hk.measurable, (Measure.map_smul C hk.measurable.aemeasurable).trans
      (congrArg (C • ·) hk.map_eq)⟩
  · rw [Measure.map_smul C hP.aemeasurable, map_coverAutomorphicMeasure hK hπ hσ ell hell S hS,
      map_coverAutomorphicMeasure hK hπ hσ ell hell S₀ hS₀,
      smul_comm C (coverHaarScalarFactor hπ : ℝ≥0∞)]
    gcongr

end Langlands.Covering.CentralCover
