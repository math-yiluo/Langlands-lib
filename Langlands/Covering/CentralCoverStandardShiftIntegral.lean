import Langlands.Covering.CentralCoverWeightedSiegelMeasure
import Langlands.Global.AdelicLocalFinitenessSiegelFrame
import Langlands.Global.AdelicSplitComponentTranslation

/-! # Integral scaling under lifted standard split translations -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology
open scoped BigOperators CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm WeightedSiegel LeftCosetSpace Langlands.QuotientIntegration

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "μA" => (Measure.haar : Measure A)
local notation "μE" => coverHaarMeasure hπ

omit [IsTopologicalGroup E] in
include hπ in
private theorem measurable_of_comp_covering {Z : Type*} [MeasurableSpace Z] {f : A → Z}
    (hf : Measurable (f ∘ π)) : Measurable f := by
  choose e he hpe using hπ.isCoveringMap.isLocalHomeomorph
  have hcov : univ ⊆ ⋃ x : E, (e x).target := by
    rintro a -
    obtain ⟨x, rfl⟩ := hπ.surjective a
    rw [congrFun (hpe x) x]
    exact mem_iUnion.mpr ⟨x, (e x).map_source (he x)⟩
  obtain ⟨I, hI, hIc⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (e x).target) (fun x => (e x).open_target) hcov
  intro S hS
  have hm (x : E) : MeasurableSet (f ⁻¹' S ∩ (e x).target) := by
    let g : (e x).target → E := fun y => (e x).symm y
    have hg : Continuous g := continuous_iff_continuousAt.mpr fun y =>
      ((e x).continuousAt_symm y.property).comp continuous_subtype_val.continuousAt
    have hg' : f ∘ (Subtype.val : (e x).target → A) = (f ∘ π) ∘ g := by
      funext y
      change f y = f (π ((e x).symm y))
      rw [congrFun (hpe x) ((e x).symm y), (e x).right_inv y.property]
    have hsub := (hf.comp hg.measurable) hS
    rw [← hg', preimage_comp] at hsub
    have himage := (e x).open_target.measurableSet.subtype_image hsub
    rwa [image_preimage_eq_inter_range, Subtype.range_coe] at himage
  have hunion : f ⁻¹' S = ⋃ x ∈ I, f ⁻¹' S ∩ (e x).target := by
    refine le_antisymm (fun y hy => ?_) (iUnion₂_subset fun _ _ => inter_subset_left)
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hIc (mem_univ y))
    exact mem_iUnion₂.mpr ⟨x, hx, hy, hxy⟩
  rw [hunion]
  exact MeasurableSet.biUnion hI fun x _ => hm x

/-- Sum a nonnegative function over the fiber of the covering projection. -/
def coverFiberSum (f : E → ℝ≥0∞) (a : A) : ℝ≥0∞ :=
  ∑ᶠ k : π.ker, f (k.val * Function.surjInv hπ.surjective a)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
theorem coverFiberSum_apply_project (f : E → ℝ≥0∞) (x : E) :
    coverFiberSum hπ f (π x) = ∑ᶠ k : π.ker, f (k.val * x) := by
  let s := Function.surjInv hπ.surjective
  let k₀ : π.ker := ⟨s (π x) * x⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, Function.rightInverse_surjInv hπ.surjective (π x),
      mul_inv_cancel]⟩
  have hk : s (π x) = k₀.val * x := by simp [k₀]
  change (∑ᶠ k : π.ker, f (k.val * s (π x))) = _
  rw [hk]
  simp only [← mul_assoc, ← Subgroup.coe_mul]
  exact finsum_comp_equiv (Equiv.mulRight k₀) (f := fun k : π.ker => f (k.val * x))

theorem measurable_coverFiberSum {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (coverFiberSum hπ f) := by
  let : Fintype π.ker := hπ.finite_ker.fintype
  apply measurable_of_comp_covering hπ
  simp only [Function.comp_def, coverFiberSum_apply_project, finsum_eq_sum_of_fintype]
  exact Finset.measurable_sum _ fun k _ => hf.comp (continuous_const.mul continuous_id).measurable

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
theorem coverFiberSum_comp_mul_left (f : E → ℝ≥0∞) (b : E) (a : A) :
    coverFiberSum hπ (fun x => f (b * x)) a = coverFiberSum hπ f (π b * a) := by
  obtain ⟨x, rfl⟩ := hπ.surjective a
  rw [← map_mul, coverFiberSum_apply_project, coverFiberSum_apply_project]
  congr 1
  funext k
  rw [← mul_assoc b, Subgroup.mem_center_iff.mp (hπ.ker_le_center k.property) b, mul_assoc]

/-- On inverse images of Borel sets, the kernel cardinal times the covering
integral equals the Haar scalar times the base integral of the fiber sum. -/
theorem lintegral_coverFiberSum {S : Set A} (hS : MeasurableSet S) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (Nat.card π.ker : ℝ≥0∞) * (∫⁻ x in π ⁻¹' S, f x ∂μE) =
      (coverHaarScalarFactor hπ : ℝ≥0∞) * (∫⁻ a in S, coverFiberSum hπ f a ∂μA) := by
  let : Fintype π.ker := hπ.finite_ker.fintype
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let m := (μE).restrict (π ⁻¹' S)
  have hSm := hS.preimage hπ.isCoveringMap.continuous.measurable
  have hpres (k : π.ker) : MeasurePreserving (fun x : E => k.val * x) m m := by
    have hpre : (fun x : E => k.val * x) ⁻¹' (π ⁻¹' S) = π ⁻¹' S := by
      ext x
      simp only [mem_preimage, map_mul, MonoidHom.mem_ker.mp k.property, one_mul]
    have h := (measurePreserving_mul_left μE k.val).restrict_preimage hSm
    rwa [hpre] at h
  have hmp : MeasurePreserving π μE ((coverHaarScalarFactor hπ : ℝ≥0∞) • μA) :=
    ⟨hπ.isCoveringMap.continuous.measurable, map_coverHaarMeasure hπ⟩
  have hmpS := hmp.restrict_preimage hS
  calc
    _ = ∑ k : π.ker, ∫⁻ x, f (k.val * x) ∂m := by
      rw [Nat.card_eq_fintype_card]
      simp only [fun k => (hpres k).lintegral_comp hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    _ = ∫⁻ x, coverFiberSum hπ f (π x) ∂m := by
      simp only [coverFiberSum_apply_project, finsum_eq_sum_of_fintype]
      exact (lintegral_finsetSum («μ» := m) (f := fun k : π.ker => fun x => f (k.val * x))
        Finset.univ (fun k _ => hf.comp (hpres k).measurable)).symm
    _ = _ := by
      exact (hmpS.lintegral_comp (measurable_coverFiberSum hπ hf)).trans
        (setLIntegral_smul_measure (coverHaarScalarFactor hπ : ℝ≥0∞) _ _)

section Standard

variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}

local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "D" => fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p₀)
local notation "U[" J "]" => standardUnipotent i ν J
local notation "V[" J "]" => adelicPoints F G U[J]

/-- The left translation integral on the lifted minimal parabolic domain has
the same radical Haar factor as the integral on the base. -/
def CoverStandardShiftIntegralStatement : Prop :=
  IsRationalLift π σ → IsConnectedReductive G → IsMaximalSplitTorus i → IsGenericCocharacter i ν →
  ∀ (J : Set (characterLattice T)), J ⊆ simpleRelativeRoots i ν →
  ∀ (j : V[J] →* E), IsUnipotentLift π σ V[J] j →
  ∀ (b : E),
    (∀ x ∈ adelicPoints F G (standardLevi i ν J), π b * x = x * π b) →
    ∀ (hb : ∀ w ∈ V[J], π b * w * (π b)⁻¹ ∈ V[J])
      (hb' : ∀ w ∈ V[J], (π b)⁻¹ * w * π b ∈ V[J]),
  ∀ (f : E → ℝ≥0∞), Measurable f →
    (∀ l ∈ Λ, ∀ x, f (l * x) = f x) →
    (∀ w : V[J], ∀ x, f (j w * x) = f x) →
  haveI : LocallyCompactSpace V[J] := (isClosed_adelicPoints_standardUnipotent F G i ν J).locallyCompactSpace
  ∫⁻ x in π ⁻¹' D, f (b * x) ∂μE =
    (mulEquivHaarChar (conjPoints F G (π b) hb hb') : ℝ≥0∞) * ∫⁻ x in π ⁻¹' D, f x ∂μE

set_option maxHeartbeats 800000 in
theorem coverStandardShiftIntegral : CoverStandardShiftIntegralStatement hπ i ν (σ := σ) := by
  intro hσ hG hi hν J hJ j hj b hL hb hb' f hf hΛ hU
  let : LocallyCompactSpace V[J] := (isClosed_adelicPoints_standardUnipotent F G i ν J).locallyCompactSpace
  let g := coverFiberSum hπ f
  have hg := measurable_coverFiberSum hπ hf
  have hGΛ : ∀ l ∈ minimalParabolicImage F G i ν, ∀ a, g (l * a) = g a := by
    intro l hl a
    have hlP : l ∈ ΓP := by rwa [parabolicPrincipalSubgroup_eq_minimalParabolicImage F i ν]
    let l' : E := parabolicRationalLift σ p₀ ⟨l, hlP⟩
    have hl' : l' ∈ Λ := ⟨⟨l, hlP⟩, rfl⟩
    have hpl : π l' = l := hσ ⟨l, parabolicPrincipalSubgroup_le F p₀ hlP⟩
    change coverFiberSum hπ f (l * a) = coverFiberSum hπ f a
    rw [← hpl, ← coverFiberSum_comp_mul_left hπ, show (fun x => f (l' * x)) = f from funext (hΛ l' hl')]
  have hGU : ∀ w ∈ V[J], ∀ a, g (w * a) = g a := by
    intro w hw a
    let w' : V[J] := ⟨w, hw⟩
    change coverFiberSum hπ f (w * a) = coverFiberSum hπ f a
    rw [← show π (j w') = w from hj.lift w', ← coverFiberSum_comp_mul_left hπ,
      show (fun x => f (j w' * x)) = f from funext (hU w')]
  have hbase := setLIntegral_mul_left_eq F G i ν (hG := hG) (hi := hi) (hν := hν) hJ
    (π b) hL hb hb' hg hGΛ hGU
  have hD := WeightedSiegel.fundamentalDomain_congr F (parabolicPrincipalSubgroup_eq_minimalParabolicImage F i ν)
      (isDiscrete_parabolicPrincipalSubgroup F p₀) (isDiscrete_minimalParabolicImage F G i ν)
  rw [← hD] at hbase
  have hDm := measurableSet_fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p₀)
  have hcount := lintegral_coverFiberSum hπ hDm hf
  have hshift := lintegral_coverFiberSum hπ hDm (f := fun x => f (b * x))
    (hf.comp (continuous_const.mul continuous_id : Continuous (fun x : E => b * x)).measurable)
  simp only [coverFiberSum_comp_mul_left] at hshift
  let n₀ : ℝ≥0∞ := Nat.card π.ker
  have hn : n₀ ≠ 0 := by
    let : Finite π.ker := hπ.finite_ker.to_subtype
    change (Nat.card π.ker : ℝ≥0∞) ≠ 0
    exact_mod_cast (Nat.card_pos : 0 < Nat.card π.ker).ne'
  have hn' : n₀ ≠ ∞ := ENNReal.natCast_ne_top _
  apply (ENNReal.mul_right_inj hn hn').mp
  dsimp only [n₀]
  rw [hshift, hbase, mul_left_comm (coverHaarScalarFactor hπ : ℝ≥0∞), ← hcount]
  ac_rfl

end Standard

end Langlands.Covering.CentralCover
