import Langlands.Shimura.Unitary.HarrisUnitaryQuotientSmoothing
import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaInputs
import Langlands.Analysis.DixmierMalliavin.LinearGroup
import Langlands.Representation.Archimedean.GKHilbertIrreducibility

/-! # Orthogonal projections onto invariant subspaces preserve smooth functions -/

noncomputable section

open MeasureTheory Function Set
open scoped ContDiff Manifold Matrix.Norms.Operator NNReal ENNReal Pointwise Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "hU" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
local notation "IU" => 𝓘(ℝ, 𝔤₀)

local instance harrisUnitarySmoothProjectionLocallyCompactSpace :
    LocallyCompactSpace (HarrisUnitaryGroup n I d) := (hU).locallyCompactSpace
local instance harrisUnitarySmoothProjectionSecondCountableTopology :
    SecondCountableTopology (HarrisUnitaryGroup n I d) :=
  secondCountableTopology_subgroup _
local instance harrisUnitarySmoothProjectionGroupMeasurableSpace :
    MeasurableSpace (HarrisUnitaryGroup n I d) := borel _
local instance harrisUnitarySmoothProjectionGroupBorelSpace :
    BorelSpace (HarrisUnitaryGroup n I d) := ⟨rfl⟩

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "q" => leftQuotientMap Δ

local instance harrisUnitarySmoothProjectionSubgroupMeasurableSpace : MeasurableSpace Δ := borel Δ
local instance harrisUnitarySmoothProjectionSubgroupBorelSpace : BorelSpace Δ := ⟨rfl⟩
local instance harrisUnitarySmoothProjectionQuotientMeasurableSpace :
    MeasurableSpace (LeftQuotient Δ) := borel _
local instance harrisUnitarySmoothProjectionQuotientBorelSpace :
    BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
local instance harrisUnitarySmoothProjectionSmoothAddCommGroup :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) := Submodule.addCommGroup _

/-- **Factorization of smooth functions on the compact quotient**: every smooth function `F` on
`Δ \ G¹` is a finite sum of right convolutions `x ↦ ∫ φᵢ(a) uᵢ(Δ x a) dμ(a)` of smooth functions
`uᵢ` on the quotient with smooth compactly supported weights `φᵢ`. Cut `F` off by a smooth
partition `β` of the identity over `Δ`, factor the compactly supported smooth function
`x ↦ β(x⁻¹) F(Δ x⁻¹)` by Dixmier–Malliavin (Theorem 3.1) and periodize the second factors. -/
theorem exists_harrisUnitarySmoothQuotient_eq_sum [DiscreteTopology Δ] [CompactSpace Q]
    (μ : Measure G¹) [μ.IsHaarMeasure] (F : S∞) :
    ∃ (m : ℕ) (φ : Fin m → G¹ → ℂ) (u : Fin m → S∞),
      (∀ i, (letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, ℂ) ∞ (φ i)) ∧
        HasCompactSupport (φ i)) ∧
      ∀ x : G¹, F.val (q x) = ∑ i, harrisUnitaryRightConvolution Δ μ (φ i) (u i).val x := by
  let h := hU
  let _ := h.chartedSpace
  have := h.lieGroup ∞
  obtain ⟨β, hβ, hβc, -, hβ1⟩ := exists_harrisUnitaryCutoff Δ
  have hFq : ContMDiff IU 𝓘(ℝ, ℂ) ∞ (fun g : G¹ => F.val (q g)) :=
    (mem_harrisUnitarySmoothQuotient_iff Δ _).1 F.2
  let f : G¹ → ℂ := fun g => β g • F.val (q g)
  have hf : ContMDiff IU 𝓘(ℝ, ℂ) ∞ f := hβ.smul hFq
  have hfc : HasCompactSupport f := hβc.smul_right
  let fi : G¹ → ℂ := fun g => f g⁻¹
  have hfi : ContMDiff IU 𝓘(ℝ, ℂ) ∞ fi := hf.comp (contMDiff_inv IU ∞)
  have hfic : HasCompactSupport fi := hfc.comp_homeomorph (Homeomorph.inv G¹)
  obtain ⟨m, φ, ψ, hφψ, hsum⟩ := h.exists_eq_sum_convolutionIntegral μ Filter.univ_mem fi hfi hfic
  let ψi : Fin m → G¹ → ℂ := fun i g => ψ i g⁻¹
  have hψi : ∀ i, ContMDiff IU 𝓘(ℝ, ℂ) ∞ (ψi i) := fun i =>
    (hφψ i).2.2.2.1.comp (contMDiff_inv IU ∞)
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i =>
    IsCompact.of_isClosed_subset hfic (isClosed_tsupport _) (hφψ i).2.2.2.2
  have hψic : ∀ i, HasCompactSupport (ψi i) := fun i =>
    (hψc i).comp_homeomorph (Homeomorph.inv G¹)
  let u : Fin m → S∞ := fun i =>
    ⟨harrisUnitaryPeriodization Δ (ψi i), harrisUnitaryPeriodization_mem Δ (hψi i) (hψic i)⟩
  refine ⟨m, φ, u, fun i => ⟨(hφψ i).1, (hφψ i).2.1⟩, fun x => ?_⟩
  -- the finitely many `γ ∈ Δ` that contribute at `x`
  let A : Set G¹ := ⋃ i, tsupport (ψi i)
  let B : Set G¹ := ⋃ i, tsupport (φ i)
  have hA : IsCompact A := isCompact_iUnion fun i => hψic i
  have hB : IsCompact B := isCompact_iUnion fun i => (hφψ i).2.1
  let Kx : Set G¹ := (fun p : G¹ × G¹ => p.1 * (x * p.2)⁻¹) '' (A ×ˢ B)
  have hKx : IsCompact Kx :=
    (hA.prod hB).image (continuous_fst.mul (continuous_const.mul continuous_snd).inv)
  have hfin : (Subtype.val ⁻¹' Kx : Set Δ).Finite :=
    ((Subgroup.isClosed_of_discreteTopology (U := Δ)).isClosedEmbedding_subtypeVal.isCompact_preimage
      hKx).finite_of_discrete
  let S : Finset Δ := hfin.toFinset
  have hS : ∀ γ : Δ, γ ∉ S → ∀ i y, φ i y * ψi i (γ.val * x * y) = 0 := by
    intro γ hγ i y
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    apply hγ
    rw [Set.Finite.mem_toFinset]
    refine ⟨(γ.val * x * y, y), ⟨mem_iUnion.2 ⟨i, subset_tsupport _ h2⟩,
      mem_iUnion.2 ⟨i, subset_tsupport _ h1⟩⟩, ?_⟩
    show γ.val * x * y * (x * y)⁻¹ = γ.val
    group
  -- the Dixmier–Malliavin factorization, read at `g⁻¹`
  have hDM : ∀ g : G¹, f g = ∑ i, ∫ y, φ i y * ψi i (g * y) ∂μ := by
    intro g
    have := congrFun hsum g⁻¹
    simp only [fi, inv_inv, Finset.sum_apply, Langlands.Hecke.convolutionIntegral] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ψi, mul_inv_rev]
  have hqγ : ∀ γ : Δ, F.val (q (γ.val * x)) = F.val (q x) := fun γ => by
    have he : q (γ.val * x) = q x := by
      change Quotient.mk _ (γ.val * x) = Quotient.mk _ x
      exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))
    rw [he]
  have hsupp : (support fun γ : Δ => f (γ.val * x)) ⊆ S := by
    intro γ hγ
    by_contra hγS
    apply hγ
    show f (γ.val * x) = 0
    rw [hDM]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (integral_congr_ae (Filter.Eventually.of_forall fun y => hS γ hγS i y)).trans
      (integral_zero _ _)
  have hFx : F.val (q x) = ∑ᶠ γ : Δ, f (γ.val * x) := by
    simp only [f, hqγ]
    rw [← finsum_smul, hβ1 x, one_smul]
  have hint : ∀ i, ∀ γ : Δ, Integrable (fun y => φ i y * ψi i (γ.val * x * y)) μ := by
    intro i γ
    exact ((hφψ i).1.continuous.mul ((hψi i).continuous.comp
      (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      ((hφψ i).2.1.mul_right (f' := fun y => ψi i (γ.val * x * y)))
  have hconv : ∀ i, harrisUnitaryRightConvolution Δ μ (φ i) (u i).val x =
      ∑ γ ∈ S, ∫ y, φ i y * ψi i (γ.val * x * y) ∂μ := by
    intro i
    rw [← integral_finsetSum S fun γ _ => hint i γ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show φ i y * harrisUnitaryPeriodization Δ (ψi i) (q (x * y)) =
      ∑ γ ∈ S, φ i y * ψi i (γ.val * x * y)
    rw [harrisUnitaryPeriodization_mk]
    by_cases hy : φ i y = 0
    · simp [hy]
    · rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun γ _ => ?_
        rw [mul_assoc]
      · intro γ hγ
        by_contra hγS
        apply hγ
        have := hS γ hγS i y
        rw [mul_assoc] at this
        exact (mul_eq_zero.1 this).resolve_left hy
  rw [hFx, finsum_eq_sum_of_support_subset _ hsupp]
  simp only [hDM, hconv]
  exact Finset.sum_comm

/-- **Smooth regularity of spectral projections** on the compact quotient of the norm-one group
(Borel–Wallach VII.3.1 with III.7.9): the orthogonal projection onto a closed subspace of a square-integrable
realization that is invariant under right translation maps the class of a smooth function to the
class of a smooth function. -/
theorem harrisUnitarySmoothProjection_preservesSmooth (n : ℕ) (I : Type) [Fintype I]
    [DecidableEq I] (d : I) :
    HarrisUnitarySmoothProjectionStatement n I d := by
  intro _ Δ hdisc hcomp L H hHc hHi F
  let _ := (isExpLieAlgebra_of_isClosed (HarrisUnitaryGroup n I d)
    (isClosed_harrisUnitaryGroup n I d)).chartedSpace
  obtain ⟨c, hc, hν⟩ := exists_harrisUnitaryQuotientL2_isCompatible Δ L
  let μ : Measure (HarrisUnitaryGroup n I d) := c • Measure.haar
  have : μ.IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul _ hc
  have := L.finite
  have : CompleteSpace H := hHc.completeSpace_coe
  obtain ⟨m, φ, u, hφ, hF⟩ := exists_harrisUnitarySmoothQuotient_eq_sum Δ μ F
  have hφi : ∀ i, Integrable (φ i) μ := fun i =>
    (hφ i).1.continuous.integrable_of_hasCompactSupport (hφ i).2
  let T : Fin m → Lp ℂ 2 L.measure → Lp ℂ 2 L.measure := fun i v =>
    ∫ g, φ i g • L.rightAction g v ∂μ
  have hsum : ∀ v : Fin m → Lp ℂ 2 L.measure, ⇑(∑ i, T i (v i)) =ᵐ[L.measure]
      fun z => ∑ i, harrisUnitaryQuotientConvolution Δ μ (φ i) (v i) z := by
    intro v
    have key : ∀ s : Finset (Fin m), ⇑(∑ i ∈ s, T i (v i)) =ᵐ[L.measure]
        fun z => ∑ i ∈ s, harrisUnitaryQuotientConvolution Δ μ (φ i) (v i) z := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 L.measure
      | insert a s ha ih =>
        have h2 : ⇑(T a (v a)) =ᵐ[L.measure] harrisUnitaryQuotientConvolution Δ μ (φ a) (v a) :=
          (harrisUnitaryQuotientL2_integral_ae_eq Δ μ L (hφi a) (v a)).2
        rw [Finset.sum_insert ha]
        refine (Lp.coeFn_add _ _).trans ?_
        filter_upwards [ih, h2] with z h1 h2
        rw [Pi.add_apply, Finset.sum_insert ha, h1, h2]
    exact key Finset.univ
  have hPT : ∀ i v, H.starProjection (T i v) = T i (H.starProjection v) := by
    intro i v
    change H.starProjection (∫ g, φ i g • L.rightAction g v ∂μ) =
      ∫ g, φ i g • L.rightAction g (H.starProjection v) ∂μ
    rw [← ContinuousLinearMap.integral_comp_comm _
      (harrisUnitaryQuotientL2_integral_ae_eq Δ μ L (hφi i) v).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change H.starProjection (φ i g • L.rightAction g v) = _
    rw [map_smul, Langlands.Archimedean.starProjection_commutes_of_invariant L.rightAction H hHc
      hHi L.inner_preserving g v]
  have hFsum : L.smoothEmbedding F = ∑ i, T i (L.smoothEmbedding (u i)) := by
    apply Lp.ext
    refine (L.smoothEmbedding_apply F).trans ((hsum _).trans ?_).symm
    refine Filter.Eventually.of_forall fun z => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    have he : ∀ i, harrisUnitaryQuotientConvolution Δ μ (φ i) (L.smoothEmbedding (u i)) =
        harrisUnitaryQuotientConvolution Δ μ (φ i) (u i).val := fun i =>
      harrisUnitaryQuotientConvolution_congr Δ μ hν (φ i) (L.smoothEmbedding_apply (u i))
    simp only [he]
    exact (hF x).symm
  let v : Fin m → Lp ℂ 2 L.measure := fun i => H.starProjection (L.smoothEmbedding (u i))
  have hmem : (fun z => ∑ i, harrisUnitaryQuotientConvolution Δ μ (φ i) (v i) z) ∈
      harrisUnitarySmoothQuotient n I d Δ := by
    have := Submodule.sum_mem (harrisUnitarySmoothQuotient n I d Δ) (t := Finset.univ)
      (f := fun i => harrisUnitaryQuotientConvolution Δ μ (φ i) (v i))
      (fun i _ => harrisUnitaryQuotientConvolution_mem Δ μ hν (hφ i).1 (hφ i).2 (v i))
    convert this using 1
    funext z
    simp only [Finset.sum_apply]
  let hs : harrisUnitarySmoothQuotient n I d Δ := ⟨_, hmem⟩
  have hP : H.starProjection (L.smoothEmbedding F) = L.smoothEmbedding hs := by
    rw [hFsum, map_sum]
    simp only [hPT]
    apply Lp.ext
    exact (hsum v).trans (L.smoothEmbedding_apply hs).symm
  refine ⟨hs, ?_, ?_⟩
  · rw [← hP]
    exact H.starProjection_apply_mem _
  · rw [← hP]
    exact H.sub_starProjection_mem_orthogonal _

end Langlands.Shimura
