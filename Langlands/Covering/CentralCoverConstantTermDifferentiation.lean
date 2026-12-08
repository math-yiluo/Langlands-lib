import Langlands.Automorphic.GroupSchemePlotSmoothIntegral
import Langlands.Covering.CentralCoverConstantTermContinuity
import Langlands.Covering.CentralCoverEnvelopingAction
import Langlands.Global.LeftCosetUnfoldingBound
import Langlands.Topology.CompactBorelSection

/-! # Archimedean differentiation of covering constant terms -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped BigOperators CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration

section ConstantTerm

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left]
  (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {φ : E → ℂ}
  {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "R" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
local notation "Γ" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j)
local notation "Q" => AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Act" => plotSmoothEnvelopingAction F G hsmooth hcalc

private def coverConstantTermMeasure : Measure Q :=
  letI : IsClosed (R : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range j)

local notation "ν" => coverConstantTermMeasure j

omit [IsTopologicalGroup E] [TopologicalSpace E] in
private theorem coverSubgroupConstantTerm_eq_section (jH : R →* E) (r : Q → R)
    (hr : ∀ q, LeftCosetSpace.mk Γ (r q) = q)
    (hφR : ∀ a : Γ, ∀ x : E, φ (jH a.val * x) = φ x) (x : E) :
    coverSubgroupConstantTerm j jH φ x = ∫ q : Q, φ (jH (r q) * x) ∂ν := by
  let : IsClosed (R : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  change (∫ q : Q, φ (jH (Quotient.out q) * x) ∂ν) = _
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  calc
    φ (jH (Quotient.out q) * x) =
        φ (jH (Quotient.out (LeftCosetSpace.mk Γ (r q))) * x) := by rw [hr]
    _ = φ (jH (r q) * x) := LeftCosetSpace.apply_out_mk Γ
      (f := fun n => φ (jH n * x)) (by
        intro a ha n
        rw [map_mul, mul_assoc, hφR ⟨a, ha⟩]) (r q)

private theorem coverConstantTerm_integrated_slice (jH : R →* E)
    (hQ : CompactSpace Q) (hjH : Continuous jH) (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (hφR : ∀ a : Γ, ∀ x : E, φ (jH a.val * x) = φ x)
    (e : E) :
    ∃ h : InfinitePlotSmoothFunctions F G,
      IsArchimedeanSlice π (coverSubgroupConstantTerm j jH φ) e h.val ∧
      ∀ D : AdelicEnvelopingAlgebra F G hsmooth,
        (Act D h).val 1 = coverSubgroupConstantTerm j jH (coverEnvelopingValue hcalc hφ D) e := by
  classical
  let : IsClosed (R : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace R := ‹IsClosed (R : Set (AdelicGroupPoints F G))›.locallyCompactSpace
  let : PolishSpace R := ‹IsClosed (R : Set (AdelicGroupPoints F G))›.polishSpace
  let : CompactSpace Q := hQ
  have hΓ := AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G (SubgroupFunctor.range j)
  let : T2Space Q := leftQuotient_t2Space Γ (Subgroup.isClosed_of_isDiscrete Γ hΓ)
  let : BorelSpace Q := AdelicSubgroupPoints.rationalQuotientBorelSpace F G (SubgroupFunctor.range j)
  let : IsProbabilityMeasure ν :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G (SubgroupFunctor.range j)
  obtain ⟨r, K, hr, hK, hrQ, hrK⟩ := Langlands.Topology.compactBorelSection R Q
    (LeftCosetSpace.mk Γ) (LeftCosetSpace.isQuotientCoveringMap_mk Γ hΓ).isCoveringMap.isLocalHomeomorph
    (LeftCosetSpace.mk_surjective Γ)
  obtain ⟨L, hL, hFixed⟩ := hφ.2.2
  choose h hh using fun a : R => hφ.2.1 (jH a * e)
  let delta (a b : R) : E := (jH a * e)⁻¹ * (jH b * e)
  let alpha (a b : R) : M := infinite F G (π (delta a b))
  have hdelta (a : R) : Continuous (delta a) :=
    continuous_const.mul (hjH.mul continuous_const)
  have halpha (a : R) : Continuous (alpha a) :=
    (infinite F G).continuous.comp (hπ.isCoveringMap.continuous.comp (hdelta a))
  have hlocal (a : R) :
      ∃ V : Set R, IsOpen V ∧ a ∈ V ∧ ∃ U ∈ 𝓝 (1 : E), ∀ b ∈ V, ∀ y ∈ U,
        φ ((jH b * e) * y) = (h a).val (alpha a b * infinite F G (π y)) := by
    have ht : Tendsto (fun p : R × E => delta a p.1 * p.2) (𝓝 (a, 1)) (𝓝 1) :=
      (((hdelta a).comp continuous_fst).mul continuous_snd).tendsto' _ _ (by simp [delta])
    have hP := ht ((hh a).eventually_apply_infinite hπ hL hFixed)
    rw [nhds_prod_eq] at hP
    obtain ⟨W, hW, U, hU, hWU⟩ := Filter.mem_prod_iff.mp hP
    obtain ⟨V, hVW, hVo, haV⟩ := mem_nhds_iff.mp hW
    refine ⟨V, hVo, haV, U, hU, fun b hb y hy => ?_⟩
    have hval : φ ((jH a * e) * (delta a b * y)) = (h a).val (infinite F G (π (delta a b * y))) :=
      hWU (show (b, y) ∈ W ×ˢ U from ⟨hVW hb, hy⟩)
    have heq : (jH a * e) * (delta a b * y) = (jH b * e) * y := by
      dsimp only [delta]
      group
    simpa only [heq, alpha, map_mul] using hval
  choose V hVo haV U hU hloc using hlocal
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo (fun a _ => mem_iUnion.mpr ⟨a, haV a⟩)
  obtain ⟨k, hk, hchoose⟩ := Langlands.Topology.exists_measurable_patch_choice
    (fun a => r ⁻¹' V a) (fun a => hr (hVo a).measurableSet)
    (fun a _ => a) (fun _ => measurable_const) s
  have hkV (q : Q) : k q ∈ s ∧ r q ∈ V (k q) := by
    obtain ⟨a, ha, hqa⟩ := mem_iUnion₂.mp (hs (hrK q))
    obtain ⟨b, hb, hqb, hkb⟩ := hchoose q ⟨a, ha, hqa⟩
    change k q = b at hkb
    rw [hkb]
    exact ⟨hb, hqb⟩
  let W := ⋂ a ∈ s, U a
  have hW : W ∈ 𝓝 (1 : E) := (Filter.biInter_finset_mem s).mpr fun a _ => hU a
  let f (q : Q) : InfinitePlotSmoothFunctions F G :=
    plotSmoothLeftTranslation F G (alpha (k q) (r q)) (h (k q))
  have hf (q : Q) : ∀ᶠ y in 𝓝 (1 : E),
      φ ((jH (r q) * e) * y) = (f q).val (infinite F G (π y)) := by
    filter_upwards [hW] with y hy
    exact hloc (k q) (r q) (hkV q).2 y (mem_iInter₂.mp hy (k q) (hkV q).1)
  let df (D : AdelicEnvelopingAlgebra F G hsmooth) (a b : R) (x : M) :=
    (Act D (h a)).val (alpha a b * x)
  have hdf (D : AdelicEnvelopingAlgebra F G hsmooth) (q : Q) (x : M) :
      (Act D (f q)).val x = df D (k q) (r q) x := by
    simp only [f, df, plotSmoothEnvelopingAction_leftTranslation hcalc, plotSmoothLeftTranslation_apply]
  have hCont (D : AdelicEnvelopingAlgebra F G hsmooth) (a : R) :
      Continuous (fun p : M × R => df D a p.2 p.1) := by
    let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    let := smoothChartedSpace F G hsmooth
    have h := ((isPlotSmooth_iff_contMDiff F G hsmooth _).mp (Act D (h a)).property).continuous
    exact h.comp (((halpha a).comp continuous_snd).mul continuous_fst)
  have hMeas (D : AdelicEnvelopingAlgebra F G hsmooth) (x : M) :
      AEStronglyMeasurable (fun q => (Act D (f q)).val x) ν := by
    simp only [hdf]
    apply Measurable.aestronglyMeasurable
    intro B hB
    have hpre : (fun q => df D (k q) (r q) x) ⁻¹' B =
        ⋃ a ∈ (s : Set R), k ⁻¹' {a} ∩ (fun q => df D a (r q) x) ⁻¹' B := by
      ext q
      simp only [mem_preimage, mem_iUnion, Finset.mem_coe, mem_inter_iff, mem_singleton_iff]
      constructor
      · intro hq
        exact ⟨k q, (hkV q).1, rfl, hq⟩
      · rintro ⟨a, _, hqa, hq⟩
        simpa only [hqa] using hq
    rw [hpre]
    refine MeasurableSet.biUnion s.finite_toSet.countable fun a _ =>
      (hk (measurableSet_singleton a)).inter ?_
    exact (((hCont D a).comp (continuous_const.prodMk continuous_id)).measurable.comp hr) hB
  have hDom (D : AdelicEnvelopingAlgebra F G hsmooth) (x : M) :
      ∃ O ∈ 𝓝 x, ∃ bound : Q → ℝ, Integrable bound ν ∧
        ∀ q : Q, ∀ y ∈ O, ‖(Act D (f q)).val y‖ ≤ bound q := by
    have hLocalBound (a : R) :
        ∃ O ∈ 𝓝 x, ∃ C : ℝ, ∀ y ∈ O, ∀ b ∈ K, ‖df D a b y‖ ≤ C := by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun b => df D a b x)
        ((hCont D a).comp (continuous_const.prodMk continuous_id)).continuousOn
      have hEvent := hK.eventually_forall_of_forall_eventually (x₀ := x)
        (P := fun y b => ‖df D a b y‖ < C + 1) fun b hb =>
          ((hCont D a).norm.continuousAt (x := (x, b))).eventually
            (gt_mem_nhds (lt_of_le_of_lt (hC b hb) (lt_add_one C)))
      exact ⟨_, hEvent, C + 1, fun y hy b hb => (hy b hb).le⟩
    choose O hO C hC using hLocalBound
    refine ⟨⋂ a ∈ s, O a, (Filter.biInter_finset_mem s).mpr fun a _ => hO a,
      fun _ => ∑ a ∈ s, |C a|, integrable_const _, fun q y hy => ?_⟩
    rw [hdf]
    exact ((hC (k q) y (mem_iInter₂.mp hy (k q) (hkV q).1) (r q) (hrK q)).trans
      (le_abs_self (C (k q)))).trans
        (Finset.single_le_sum (f := fun a => |C a|) (fun a _ => abs_nonneg (C a)) (hkV q).1)
  obtain ⟨g, hg⟩ := plotSmoothIntegral F G d hsmooth hcalc Q ν f hMeas hDom
  have hg1 (x : M) : g.val x = ∫ q : Q, (f q).val x ∂ν := by
    simpa only [map_one, Module.End.one_apply] using hg 1 x
  refine ⟨g, IsArchimedeanSlice.of_eventually_apply_infinite ?_, fun D => ?_⟩
  · filter_upwards [hW] with y hy
    rw [coverSubgroupConstantTerm_eq_section j jH r hrQ hφR, hg1]
    exact integral_congr_ae (Eventually.of_forall fun q => by
      change φ (jH (r q) * (e * y)) = (f q).val (infinite F G (π y))
      rw [← mul_assoc]
      exact hloc (k q) (r q) (hkV q).2 y (mem_iInter₂.mp hy (k q) (hkV q).1))
  · have hDR (a : Γ) (x : E) :
        coverEnvelopingValue hcalc hφ D (jH a.val * x) = coverEnvelopingValue hcalc hφ D x := by
      simpa only [one_mul] using coverEnvelopingValue_left_covariant hcalc hπ hφ D
        (jH a.val) 1 (fun z => by rw [one_mul, hφR a]) x
    rw [hg, coverSubgroupConstantTerm_eq_section j jH r hrQ hDR]
    exact integral_congr_ae (Eventually.of_forall fun q =>
      (coverEnvelopingValue_of_slice hcalc hπ hφ D
        (IsArchimedeanSlice.of_eventually_apply_infinite (hf q))).symm)

end ConstantTerm

/-- Constant terms over compact rational quotients preserve smoothness and
center finiteness and commute with the archimedean enveloping action. -/
def CoverConstantTermDifferentiationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left]
    (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left],
    CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)) →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsFiniteCentralCovering π →
    let R := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
    let Γ := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j)
    ∀ (jH : R →* E), Continuous jH →
    ∀ (φ : E → ℂ) (hφ : IsSmoothFunction π φ),
      (∀ a : Γ, ∀ x : E, φ (jH a.val * x) = φ x) →
      ∃ hct : IsSmoothFunction π (coverSubgroupConstantTerm j jH φ),
        (∀ D : AdelicEnvelopingAlgebra F G hsmooth,
          coverEnvelopingValue hcalc hct D =
            coverSubgroupConstantTerm j jH (coverEnvelopingValue hcalc hφ D)) ∧
        (IsCenterFinite hsmooth hcalc π φ →
          IsCenterFinite hsmooth hcalc π (coverSubgroupConstantTerm j jH φ))

theorem coverConstantTermDifferentiation : CoverConstantTermDifferentiationStatement.{u, v} := by
  intro F _ _ G H _ _ _ j _ hQ E _ _ _ π d hsmooth hcalc hπ R Γ jH hjH φ hφ hφR
  have hContinuous := (coverConstantTermContinuity F G H j hQ E jH hjH φ hφ.1 hφR).1
  have hSlice (e : E) := coverConstantTerm_integrated_slice j hcalc jH hQ hjH hπ hφ hφR e
  obtain ⟨L, hL, hFixed⟩ := hφ.2.2
  have hct : IsSmoothFunction π (coverSubgroupConstantTerm j jH φ) := by
    refine ⟨hContinuous, fun e => ?_, ⟨L, hL, fun y hy e => ?_⟩⟩
    · obtain ⟨h, hh, _⟩ := hSlice e
      exact ⟨h, hh⟩
    · let : IsClosed (R : Set (AdelicGroupPoints F G)) :=
        AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
      unfold coverSubgroupConstantTerm
      exact integral_congr_ae (Eventually.of_forall fun q => by
        change φ (jH (Quotient.out q) * (e * y)) = φ (jH (Quotient.out q) * e)
        rw [← mul_assoc, hFixed y hy])
  have hComm (D : AdelicEnvelopingAlgebra F G hsmooth) :
      coverEnvelopingValue hcalc hct D =
        coverSubgroupConstantTerm j jH (coverEnvelopingValue hcalc hφ D) := by
    funext e
    obtain ⟨h, hh, hAct⟩ := hSlice e
    exact (coverEnvelopingValue_of_slice hcalc hπ hct D hh).trans (hAct D)
  refine ⟨hct, hComm, fun ⟨J, hJ, hAnn⟩ => ⟨J, hJ, fun z hz e h hh => ?_⟩⟩
  have hZero : coverEnvelopingValue hcalc hφ z.val = 0 := by
    funext x
    obtain ⟨h', hh'⟩ := hφ.2.1 x
    rw [coverEnvelopingValue_of_slice hcalc hπ hφ z.val hh']
    exact hAnn z hz x h' hh'
  change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val h).val 1 = 0
  rw [← coverEnvelopingValue_of_slice hcalc hπ hct z.val hh, hComm, hZero]
  simp [coverSubgroupConstantTerm]

end Langlands.Covering.CentralCover
