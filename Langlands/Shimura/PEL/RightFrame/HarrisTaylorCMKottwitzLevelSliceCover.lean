import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelSlices
import Langlands.Analysis.Local.QuotientKernelSupport
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Level-fixed vectors are detected by the level slices

Let `Q = Λ \ (G₁ × G(𝔸_f))` be the rational quotient, `ν` a finite right-invariant measure on
`Q`, `J` an open subgroup of `G(𝔸_f)` and `κ` a probability measure carried by `J` and invariant
under left multiplication by `J` (for example a normalized Haar measure of a compact `J`).

* `levelAverage` averages a function on `Q` over the finite right translations `(1, g)` with
  respect to `κ`. The average is invariant under `(1, k)`, `k ∈ J`, at every point, and for a
  vector of `L²(ν)` fixed by these translations it agrees with the vector almost everywhere.
* `levelSliceDescent` descends a function invariant under `(1, k)`, `k ∈ J`, along the level
  slice over `x` to the arithmetic quotient `Δ_x \ G'`.
* `exists_levelSliceEmbedding_ae_eq_indicator`: the restriction to the level slice of a
  level-fixed vector lies in the image of the slice embedding `E_x`.
* `eq_zero_of_inner_levelSliceEmbedding_eq_zero`: for compact `Q`, discrete `Λ` and compact `J`,
  a level-fixed vector orthogonal to the images of all slice embeddings vanishes.

The Borel σ-algebra on `G(𝔸_f)` is introduced as a local instance, and `G(𝔸_f)` is assumed
second countable where the joint measurability of `(q, g) ↦ q · (1, g)` is used.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G₁" => (normOne σ)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
local notation "Q" => LeftQuotient (rationalSubgroup σ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace (AlgebraInvolution.FiniteAdelicPoints σ) :=
  borel (AlgebraInvolution.FiniteAdelicPoints σ)
private local instance : BorelSpace (AlgebraInvolution.FiniteAdelicPoints σ) := ⟨rfl⟩

/-! ## Averaging over the level -/

section Average

variable [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints σ)]

/-- Right translation `(q, g) ↦ q · (1, g)` by finite adelic points is jointly continuous. -/
theorem continuous_finiteRightTranslate :
    Continuous fun p : LeftQuotient (rationalSubgroup σ) × AlgebraInvolution.FiniteAdelicPoints σ =>
      rightTranslate Λ ((1, p.2) : H) p.1 := by
  let ι : Gf → H := fun g => (1, g)
  have h1 : Continuous ι :=
    (continuous_const.prodMk continuous_id : Continuous fun g : Gf => ((1 : G₁), g))
  have h3 : Continuous fun p : H × Gf => leftQuotientMap Λ (p.1 * ι p.2) :=
    continuous_quotient_mk'.comp (continuous_fst.mul (h1.comp continuous_snd))
  rw [← ((leftQuotient_isOpenQuotientMap Λ).prodMap IsOpenQuotientMap.id).continuous_comp_iff]
  exact h3

variable (κ : Measure (AlgebraInvolution.FiniteAdelicPoints σ))

/-- The average `q ↦ ∫ w (q · (1, g)) dκ(g)` of a function on the quotient over finite right
translations. -/
def levelAverage (w : LeftQuotient (rationalSubgroup σ) → ℂ) :
    LeftQuotient (rationalSubgroup σ) → ℂ :=
  fun q => ∫ g, w (rightTranslate Λ ((1, g) : H) q) ∂κ

variable (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints σ))

/-- If `κ` is invariant under left multiplication by `J`, the average is invariant under right
translation by `(1, k)` for `k ∈ J`, at every point. -/
theorem levelAverage_rightTranslate
    (hκ : ∀ k ∈ J, MeasurePreserving (fun g => k * g) κ κ)
    (w : LeftQuotient (rationalSubgroup σ) → ℂ) {k : AlgebraInvolution.FiniteAdelicPoints σ}
    (hk : k ∈ J) (q : LeftQuotient (rationalSubgroup σ)) :
    levelAverage σ κ w (rightTranslate Λ ((1, k) : H) q) = levelAverage σ κ w q := by
  let l : H := (1, k)
  change ∫ g, w (rightTranslate Λ ((1, g) : H) (rightTranslate Λ l q)) ∂κ = _
  have he : ∀ g : Gf, rightTranslate Λ ((1, g) : H) (rightTranslate Λ l q) =
      rightTranslate Λ ((1, k * g) : H) q := by
    intro g
    let m : H := (1, g)
    have hlm : l * m = ((1, k * g) : H) := by
      change (((1 : G₁) * 1, k * g) : G₁ × Gf) = ((1 : G₁), k * g)
      rw [mul_one]
    change rightTranslate Λ m (rightTranslate Λ l q) = _
    rw [rightTranslate_mul, hlm]
  simp_rw [he]
  exact (hκ k hk).integral_comp (measurableEmbedding_mulLeft k)
    (fun g => w (rightTranslate Λ ((1, g) : H) q))

variable [IsProbabilityMeasure κ]

theorem stronglyMeasurable_levelAverage {w : LeftQuotient (rationalSubgroup σ) → ℂ}
    (hw : StronglyMeasurable w) : StronglyMeasurable (levelAverage σ κ w) := by
  have hf : StronglyMeasurable fun p : Q × Gf => w (rightTranslate Λ ((1, p.2) : H) p.1) :=
    hw.comp_measurable (continuous_finiteRightTranslate σ).measurable
  exact hf.integral_prod_right'

variable (ν : Measure (LeftQuotient (rationalSubgroup σ))) [IsFiniteMeasure ν]
  (hν : ∀ g : QuotientPoints σ, MeasurePreserving (rightTranslate (rationalSubgroup σ) g) ν ν)

/-- A vector of `L²(ν)` fixed by the finite translations `(1, k)`, `k ∈ J`, agrees almost
everywhere with its level average when `κ` is a probability measure carried by `J`. -/
theorem levelAverage_ae_eq (hκJ : ∀ᵐ g ∂κ, g ∈ J) (w : Lp ℂ 2 ν)
    (hw : ∀ k ∈ J, quotientRightRegular Λ ν hν ((1, k) : H) w = w) :
    levelAverage σ κ w =ᵐ[ν] w := by
  have h1 : ∀ k ∈ J, ∀ᵐ q ∂ν, w (rightTranslate Λ ((1, k) : H) q) = w q := by
    intro k hk
    have h := quotientRightRegular_coeFn Λ ν hν ((1, k) : H) w
    rw [hw k hk] at h
    filter_upwards [h] with q hq
    exact hq.symm
  have h2 : ∀ᵐ g ∂κ, ∀ᵐ q ∂ν, w (rightTranslate Λ ((1, g) : H) q) = w q :=
    hκJ.mono fun g hg => h1 g hg
  have hmeas : MeasurableSet {p : Q × Gf | w (rightTranslate Λ ((1, p.2) : H) p.1) = w p.1} :=
    measurableSet_eq_fun
      ((Lp.stronglyMeasurable w).measurable.comp (continuous_finiteRightTranslate σ).measurable)
      ((Lp.stronglyMeasurable w).measurable.comp measurable_fst)
  have h3 : ∀ᵐ q ∂ν, ∀ᵐ g ∂κ, w (rightTranslate Λ ((1, g) : H) q) = w q :=
    (Measure.ae_ae_comm hmeas).mpr h2
  filter_upwards [h3] with q hq
  change ∫ g, w (rightTranslate Λ ((1, g) : H) q) ∂κ = w q
  rw [integral_congr_ae hq, integral_const, probReal_univ, one_smul]

end Average

/-! ## Factorization through the slice projection -/

section Factor

variable {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (η : normOne σ ≃ₜ* G') (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints σ))
  (x : AlgebraInvolution.FiniteAdelicPoints σ)

/-- A function on the quotient that is invariant under right translation by `(1, k)`, `k ∈ J`,
descends along the slice over `x`: `Δ_x u ↦ w (Λ (η⁻¹ u, x))`. -/
def levelSliceDescent (w : LeftQuotient (rationalSubgroup σ) → ℂ)
    (hw : ∀ k ∈ J, ∀ q, w (rightTranslate Λ ((1, k) : H) q) = w q) :
    LeftQuotient (levelSliceSubgroup σ η J x) → ℂ :=
  Quotient.lift (fun u : G' => w (leftQuotientMap Λ ((η.symm u, x) : H))) (by
    intro u u' huu'
    obtain ⟨γ, hγ, h1, h2⟩ := QuotientGroup.rightRel_apply.mp huu'
    let ι : Gf → H := fun g => (1, g)
    let a : H := (η.symm u, x)
    let a' : H := (η.symm u', x)
    have hu' : η.symm u' = γ.1 * η.symm u := by
      rw [h1, ← map_mul, inv_mul_cancel_right]
    have hk : (x⁻¹ * γ.2 * x)⁻¹ ∈ J := J.inv_mem h2
    have he : leftQuotientMap Λ a' = rightTranslate Λ (ι (x⁻¹ * γ.2 * x)⁻¹)
        (leftQuotientMap Λ a) := by
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      have hb : a * ι (x⁻¹ * γ.2 * x)⁻¹ * a'⁻¹ = γ⁻¹ := by
        refine Prod.ext ?_ ?_
        · change η.symm u * 1 * (η.symm u')⁻¹ = γ.1⁻¹
          rw [hu']
          group
        · change x * (x⁻¹ * γ.2 * x)⁻¹ * x⁻¹ = γ.2⁻¹
          group
      change a * ι (x⁻¹ * γ.2 * x)⁻¹ * a'⁻¹ ∈ Λ
      rw [hb]
      exact (rationalSubgroup σ).inv_mem hγ
    change w (leftQuotientMap Λ a) = w (leftQuotientMap Λ a')
    rw [he]
    exact (hw _ hk _).symm)

/-- On the level slice, the descended function composed with the slice projection is the
original function. -/
theorem levelSliceDescent_levelSliceProj (w : LeftQuotient (rationalSubgroup σ) → ℂ)
    (hw : ∀ k ∈ J, ∀ q, w (rightTranslate Λ ((1, k) : H) q) = w q)
    {q : LeftQuotient (rationalSubgroup σ)} (hq : q ∈ levelSlice σ J x) :
    levelSliceDescent σ η J x w hw (levelSliceProj σ η J x q) = w q := by
  obtain ⟨h, hh, rfl⟩ := hq
  rw [levelSliceProj_mk σ η J x h hh]
  let ι : Gf → H := fun g => (1, g)
  let b : H := (h.1, x)
  change w (leftQuotientMap Λ ((η.symm (η h.1), x) : H)) = w (leftQuotientMap Λ h)
  rw [ContinuousMulEquiv.symm_apply_apply]
  have he : leftQuotientMap Λ h = rightTranslate Λ (ι (x⁻¹ * h.2)) (leftQuotientMap Λ b) := by
    have hb : b * ι (x⁻¹ * h.2) = h := by
      refine Prod.ext ?_ ?_
      · change h.1 * 1 = h.1
        rw [mul_one]
      · change x * (x⁻¹ * h.2) = h.2
        group
    change leftQuotientMap Λ h = leftQuotientMap Λ (b * ι (x⁻¹ * h.2))
    rw [hb]
  rw [he]
  exact (hw _ hh _).symm

theorem measurable_levelSliceDescent [T2Space G'] [LocallyCompactSpace G']
    [SecondCountableTopology G'] (hΔ : IsClosed (levelSliceSubgroup σ η J x : Set G'))
    {w : LeftQuotient (rationalSubgroup σ) → ℂ}
    (hw : ∀ k ∈ J, ∀ q, w (rightTranslate Λ ((1, k) : H) q) = w q) (hm : Measurable w) :
    Measurable (levelSliceDescent σ η J x w hw) := by
  let : MeasurableSpace G' := borel G'
  have : BorelSpace G' := ⟨rfl⟩
  rw [measurable_quotient_iff (levelSliceSubgroup σ η J x) hΔ]
  let e : G' → H := fun u => (η.symm u, x)
  have he : Continuous e :=
    (η.symm.continuous.prodMk continuous_const : Continuous fun u : G' => (η.symm u, x))
  exact hm.comp (continuous_quotient_mk'.comp he).measurable

variable [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints σ)]
  (κ : Measure (AlgebraInvolution.FiniteAdelicPoints σ)) [IsProbabilityMeasure κ]
  (ν : Measure (LeftQuotient (rationalSubgroup σ))) [IsFiniteMeasure ν]
  (hν : ∀ g : QuotientPoints σ, MeasurePreserving (rightTranslate (rationalSubgroup σ) g) ν ν)

/-- **Level-fixed vectors factor through the slices.** If `w ∈ L²(ν)` is fixed by the finite
translations `(1, k)`, `k ∈ J`, then its restriction to the level slice over `x` lies in the
image of the slice embedding. -/
theorem exists_levelSliceEmbedding_ae_eq_indicator [T2Space G'] [LocallyCompactSpace G']
    [SecondCountableTopology G'] (hΔ : IsClosed (levelSliceSubgroup σ η J x : Set G'))
    (hκ : ∀ k ∈ J, MeasurePreserving (fun g => k * g) κ κ) (hκJ : ∀ᵐ g ∂κ, g ∈ J)
    (w : Lp ℂ 2 ν) (hw : ∀ k ∈ J, quotientRightRegular Λ ν hν ((1, k) : H) w = w) :
    ∃ φ : Lp ℂ 2 (levelSliceMeasure σ η J x ν),
      (levelSliceEmbedding σ η J x ν φ : LeftQuotient (rationalSubgroup σ) → ℂ) =ᵐ[ν]
        (levelSlice σ J x).indicator w := by
  have hU := (isOpen_levelSlice σ J x).measurableSet
  have hinv : ∀ k ∈ J, ∀ q, levelAverage σ κ w (rightTranslate Λ ((1, k) : H) q) =
      levelAverage σ κ w q :=
    fun k hk q => levelAverage_rightTranslate σ κ J hκ w hk q
  have hsm := stronglyMeasurable_levelAverage σ κ (Lp.stronglyMeasurable w)
  have hae := levelAverage_ae_eq σ κ J ν hν hκJ w hw
  have hψm := measurable_levelSliceDescent σ η J x hΔ hinv hsm.measurable
  have hψ : ∀ q ∈ levelSlice σ J x, levelSliceDescent σ η J x _ hinv
      (levelSliceProj σ η J x q) = levelAverage σ κ w q :=
    fun q hq => levelSliceDescent_levelSliceProj σ η J x _ hinv hq
  have hmem : MemLp (levelSliceDescent σ η J x _ hinv) 2 (levelSliceMeasure σ η J x ν) := by
    rw [levelSliceMeasure, memLp_map_measure_iff hψm.aestronglyMeasurable
      (measurable_levelSliceProj σ η J x).aemeasurable]
    refine ((Lp.memLp w).restrict (levelSlice σ J x)).ae_eq ?_
    filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hae] with q hq hq'
    rw [Function.comp_apply, hψ q hq, hq']
  refine ⟨hmem.toLp _, (levelSliceEmbedding_coeFn σ η J x ν _).trans ?_⟩
  have h1 := (measurePreserving_levelSliceProj σ η J x ν).quasiMeasurePreserving.ae_eq_comp
    hmem.coeFn_toLp
  have h1' := (ae_restrict_iff' hU).mp h1
  filter_upwards [h1', hae] with q hq hq'
  by_cases hqU : q ∈ levelSlice σ J x
  · rw [indicator_of_mem hqU, indicator_of_mem hqU]
    refine (hq hqU).trans ?_
    rw [Function.comp_apply, hψ q hqU, hq']
  · rw [indicator_of_notMem hqU, indicator_of_notMem hqU]

/-- **The level slices detect level-fixed vectors.** Let `Q` be compact, `Λ` discrete and `J`
compact. If `w ∈ L²(ν)` is fixed by the finite translations `(1, k)`, `k ∈ J`, and is orthogonal
to the image of every slice embedding, then `w = 0`. -/
theorem eq_zero_of_inner_levelSliceEmbedding_eq_zero [T2Space G'] [LocallyCompactSpace G']
    [SecondCountableTopology G'] [CompactSpace (LeftQuotient (rationalSubgroup σ))]
    [T2Space (QuotientPoints σ)] [WeaklyLocallyCompactSpace (normOne σ)]
    [DiscreteTopology (rationalSubgroup σ)]
    (hJc : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints σ)))
    (hκ : ∀ k ∈ J, MeasurePreserving (fun g => k * g) κ κ) (hκJ : ∀ᵐ g ∂κ, g ∈ J)
    (w : Lp ℂ 2 ν) (hw : ∀ k ∈ J, quotientRightRegular Λ ν hν ((1, k) : H) w = w)
    (h : ∀ (x : AlgebraInvolution.FiniteAdelicPoints σ)
      (φ : Lp ℂ 2 (levelSliceMeasure σ η J x ν)),
      inner ℂ (levelSliceEmbedding σ η J x ν φ) w = 0) :
    w = 0 := by
  have hU0 : ∀ x : Gf, ∀ᵐ q ∂ν, q ∈ levelSlice σ J x → w q = 0 := by
    intro x
    have := discreteTopology_levelSliceSubgroup σ η J x hJc
    have hΔ : IsClosed (levelSliceSubgroup σ η J x : Set G') :=
      Subgroup.isClosed_of_discreteTopology
    obtain ⟨φ, hφ⟩ := exists_levelSliceEmbedding_ae_eq_indicator σ η J x κ ν hν hΔ hκ hκJ w hw
    set u := levelSliceEmbedding σ η J x ν φ
    have hinner : inner ℂ u w = inner ℂ u u := by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ] with q hq
      rw [hq]
      by_cases hqU : q ∈ levelSlice σ J x
      · rw [indicator_of_mem hqU]
      · rw [indicator_of_notMem hqU, inner_zero_left, inner_zero_left]
    have hu : u = 0 := by
      have h0 := h x φ
      rw [hinner] at h0
      exact inner_self_eq_zero.mp h0
    have hu' : (u : LeftQuotient (rationalSubgroup σ) → ℂ) =ᵐ[ν] 0 := by
      rw [hu]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hφ, hu'] with q h1 h2 hqU
    rw [h2, indicator_of_mem hqU] at h1
    exact h1.symm
  have hcover : ∀ q : Q, ∃ x : Gf, q ∈ levelSlice σ J x := by
    intro q
    induction q using Quotient.inductionOn with
    | h h =>
      refine ⟨h.2, h, ?_, rfl⟩
      change h.2⁻¹ * h.2 ∈ J
      rw [inv_mul_cancel]
      exact J.one_mem
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Gf => levelSlice σ J x)
    (fun x => isOpen_levelSlice σ J x) (fun q _ => mem_iUnion.mpr (hcover q))
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [(eventually_all_finset t).mpr (fun x _ => hU0 x)] with q hq
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp (ht (mem_univ q))
  exact hq x hx hqx

end Factor

end Langlands.Shimura.KottwitzGlobal
