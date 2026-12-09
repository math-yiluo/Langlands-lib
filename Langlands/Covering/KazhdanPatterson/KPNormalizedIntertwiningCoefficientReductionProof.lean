import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientReductionStatement
import Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingAbstract
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit
import Langlands.Covering.GenuineBorelFlatTorusLaw
import Langlands.Covering.GenuineBorelFlatFamilies
import Langlands.Analysis.Meromorphic.IdentityTheorem

/-!
# The normalized intertwining coefficients from the normalized intertwining operators: proof

This module proves `KPNormalizedIntertwiningCoefficientReduction`: the factorization of every
continuation of the Kazhdan–Patterson intertwining integrals by completed root L-function ratios
(`KPNormalizedIntertwiningCoefficientStatement`) follows from the existence of a family of
normalized intertwining operators (`KPNormalizedIntertwiningExistenceStatement`).

* `NormalizedCoefficient.eq_of_eq_on_open`: an identity `P M = Q H` between a meromorphic `M`
  and a holomorphic `H`, with `P`, `Q` finite products of meromorphic functions of one variable
  composed with entire functions, extends from an open set to a convex open set (identity
  theorem after clearing the poles locally, `NormalizedCoefficient.exists_clearing`).
* `NormalizedCoefficient.exists_coefficient_of_normalized`: the cover-free step. A continuation
  `M` equal to `‖t‖^{-wν} I(ν)` on the dominant cone and a function `Nv` holomorphic on the strip
  with `(∏ Λ(1 + z)) I = (∏ Λ'(1 - z)) Nv` on the dominant cone give the normalized coefficient
  `h(ν) = ‖t‖^{-wν} Nv(ν)`.
* `kpNormalizedIntertwiningCoefficientProperties_of_existence` and
  `kpNormalizedIntertwiningCoefficientReduction`: the cover, with `Nv(ν) = N w (F ν) g` for a
  family `N` of normalized intertwining operators and the flat family `F` through the section.

See the paired Markdown.
-/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

namespace NormalizedCoefficient

open Set Metric

variable {r : ℕ}

/-- A finite product of functions differentiable at `x` is differentiable at `x`. -/
theorem differentiableAt_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    (s : Finset ι) {f : ι → E → ℂ} {x : E} (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Local clearing of poles.** Let `L p` (`p ∈ N`) be meromorphic on `ℂ` and `u p` entire. Near a
point `x` there are an entire function `q` and a function `φ`, differentiable near `x`, with
`φ = q · ∏_{p ∈ N} L p ∘ u p` everywhere; `q` vanishes only where `u p ν = u p x` for some
`p ∈ N`, and near `x` each `L p` is analytic at `u p ν` unless `u p ν = u p x`. Here
`q ν = ∏_p (u p ν - u p x)^{m_p}` with `m_p` the order needed to make
`(s - u p x)^{m_p} L p (s)` analytic at `u p x`. -/
theorem exists_clearing {N : Finset (Fin r × Fin r)} {L : Fin r × Fin r → ℂ → ℂ}
    {u : Fin r × Fin r → (Fin r → ℂ) → ℂ} (hu : ∀ p, Differentiable ℂ (u p))
    (hL : ∀ p ∈ N, MeromorphicOn (L p) univ) (x : Fin r → ℂ) :
    ∃ q φ : (Fin r → ℂ) → ℂ, Differentiable ℂ q ∧ (∀ᶠ ν in 𝓝 x, DifferentiableAt ℂ φ ν) ∧
      (∀ ν, φ ν = q ν * ∏ p ∈ N, L p (u p ν)) ∧
      (∀ ν, (∀ p ∈ N, u p ν ≠ u p x) → q ν ≠ 0) ∧
      (∀ᶠ ν in 𝓝 x, ∀ p ∈ N, u p ν ≠ u p x → AnalyticAt ℂ (L p) (u p ν)) := by
  have hm : ∀ p ∈ N, ∃ m : ℕ, AnalyticAt ℂ (fun s => (s - u p x) ^ m • L p s) (u p x) :=
    fun p hp => hL p hp (u p x) (mem_univ _)
  choose! m hm using hm
  refine ⟨fun ν => ∏ p ∈ N, (u p ν - u p x) ^ m p,
    fun ν => ∏ p ∈ N, (fun s => (s - u p x) ^ m p • L p s) (u p ν), ?_, ?_, ?_, ?_, ?_⟩
  · intro ν
    exact differentiableAt_prod N fun p _ => ((hu p ν).sub_const _).pow _
  · have h : ∀ p ∈ N, ∀ᶠ ν in 𝓝 x,
        AnalyticAt ℂ (fun s => (s - u p x) ^ m p • L p s) (u p ν) :=
      fun p hp => ((hu p).continuous.tendsto x).eventually (hm p hp).eventually_analyticAt
    filter_upwards [(eventually_all_finset N).2 h] with ν hν
    exact differentiableAt_prod N fun p hp => (hν p hp).differentiableAt.comp ν (hu p ν)
  · intro ν
    simp only [smul_eq_mul]
    exact Finset.prod_mul_distrib
  · intro ν hν
    exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (sub_ne_zero.mpr (hν p hp))
  · have h : ∀ p ∈ N, ∀ᶠ ν in 𝓝 x, u p ν ≠ u p x → AnalyticAt ℂ (L p) (u p ν) := by
      intro p hp
      have h1 := (hL p hp (u p x) (mem_univ _)).eventually_analyticAt
      rw [eventually_nhdsWithin_iff] at h1
      exact ((hu p).continuous.tendsto x).eventually h1
    exact (eventually_all_finset N).2 h

/-- **Identity theorem for normalized coefficients.** Let `N` be a finite index set, `L p` and
`L' p` (`p ∈ N`) meromorphic functions on `ℂ`, `u p`, `u' p` entire functions such that for every
`x` the points `ν` with `u p ν ≠ u p x` and `u' p ν ≠ u' p x` for all `p ∈ N` are dense, `M`
meromorphic on the open dense set `DM` (`IsMeromorphicOn`), `H` holomorphic on the convex open set
`S`, and `V` open with `V ∩ S` nonempty. Write `P ν = ∏_{p ∈ N} L p (u p ν)` and
`Q ν = ∏_{p ∈ N} L' p (u' p ν)`. If `P ν M ν = Q ν H ν` at the points of `V ∩ S ∩ DM` where all
the values `L p (u p ν)`, `L' p (u' p ν)` are analytic, the same holds at every such point of
`S ∩ DM`. -/
theorem eq_of_eq_on_open {N : Finset (Fin r × Fin r)} {u u' : Fin r × Fin r → (Fin r → ℂ) → ℂ}
    (hu : ∀ p, Differentiable ℂ (u p)) (hu' : ∀ p, Differentiable ℂ (u' p))
    (hR : ∀ x, Dense {ν | ∀ p ∈ N, u p ν ≠ u p x ∧ u' p ν ≠ u' p x})
    {L L' : Fin r × Fin r → ℂ → ℂ} (hL : ∀ p ∈ N, MeromorphicOn (L p) univ)
    (hL' : ∀ p ∈ N, MeromorphicOn (L' p) univ)
    {S V DM : Set (Fin r → ℂ)} (hSo : IsOpen S) (hSc : Convex ℝ S) (hVo : IsOpen V)
    (hVS : (V ∩ S).Nonempty) {M H : (Fin r → ℂ) → ℂ}
    (hM : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) M DM) (hH : DifferentiableOn ℂ H S)
    (hV : ∀ ν ∈ V ∩ S, ν ∈ DM →
      (∀ p ∈ N, AnalyticAt ℂ (L p) (u p ν) ∧ AnalyticAt ℂ (L' p) (u' p ν)) →
      (∏ p ∈ N, L p (u p ν)) * M ν = (∏ p ∈ N, L' p (u' p ν)) * H ν) :
    ∀ ν ∈ S, ν ∈ DM →
      (∀ p ∈ N, AnalyticAt ℂ (L p) (u p ν) ∧ AnalyticAt ℂ (L' p) (u' p ν)) →
      (∏ p ∈ N, L p (u p ν)) * M ν = (∏ p ∈ N, L' p (u' p ν)) * H ν := by
  set A : (Fin r → ℂ) → Prop :=
    fun ν => ∀ p ∈ N, AnalyticAt ℂ (L p) (u p ν) ∧ AnalyticAt ℂ (L' p) (u' p ν) with hA_def
  set Φ : (Fin r → ℂ) → ℂ := fun ν =>
    (∏ p ∈ N, L p (u p ν)) * M ν - (∏ p ∈ N, L' p (u' p ν)) * H ν with hΦ_def
  obtain ⟨hDMo, hDMd, hMd, hloc⟩ := isMeromorphicOn_iff.mp hM
  set Z : Set (Fin r → ℂ) := {x | ∀ᶠ y in 𝓝 x, y ∈ DM → A y → Φ y = 0} with hZ_def
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hRo : ∀ x, IsOpen {ν | ∀ p ∈ N, u p ν ≠ u p x ∧ u' p ν ≠ u' p x} := by
    intro x
    have : {ν | ∀ p ∈ N, u p ν ≠ u p x ∧ u' p ν ≠ u' p x} =
        ⋂ p ∈ N, ({ν | u p ν ≠ u p x} ∩ {ν | u' p ν ≠ u' p x}) := by
      ext ν; simp
    rw [this]
    exact isOpen_biInter_finset fun p _ =>
      (isOpen_ne_fun (hu p).continuous continuous_const).inter
        (isOpen_ne_fun (hu' p).continuous continuous_const)
  have hclos : closure Z ∩ S ⊆ Z := by
    rintro x ⟨hxZ, hxS⟩
    obtain ⟨W, hWo, hWc, hxW, g, k, hg, hgne, hk, hgk⟩ := hloc x
    obtain ⟨q, φ, hq, hφ, hφq, hq0, han⟩ := exists_clearing (N := N) (L := L) hu hL x
    obtain ⟨q', φ', hq', hφ', hφq', hq0', han'⟩ := exists_clearing (N := N) (L := L') hu' hL' x
    set R : Set (Fin r → ℂ) := {ν | ∀ p ∈ N, u p ν ≠ u p x ∧ u' p ν ≠ u' p x} with hR_def
    have hev : ∀ᶠ y in 𝓝 x, y ∈ W ∧ y ∈ S ∧ DifferentiableAt ℂ φ y ∧ DifferentiableAt ℂ φ' y ∧
        (∀ p ∈ N, u p y ≠ u p x → AnalyticAt ℂ (L p) (u p y)) ∧
        (∀ p ∈ N, u' p y ≠ u' p x → AnalyticAt ℂ (L' p) (u' p y)) := by
      filter_upwards [hWo.mem_nhds hxW, hSo.mem_nhds hxS, hφ.eventually_nhds, hφ'.eventually_nhds,
        han, han'] with y h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3.self_of_nhds, h4.self_of_nhds, h5, h6⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    set B := ball x ε with hB_def
    have hBA : ∀ y ∈ B, y ∈ R → A y := fun y hy hyR p hp =>
      ⟨(hball y hy).2.2.2.2.1 p hp (hyR p hp).1, (hball y hy).2.2.2.2.2 p hp (hyR p hp).2⟩
    set G : (Fin r → ℂ) → ℂ := fun y => g y * q y * q' y with hG_def
    set Ψ : (Fin r → ℂ) → ℂ := fun y => φ y * q' y * k y - g y * q y * φ' y * H y with hΨ_def
    have hΨd : DifferentiableOn ℂ Ψ B := by
      intro y hy
      obtain ⟨hyW, hyS, hφy, hφ'y, -, -⟩ := hball y hy
      have hgy := hg.differentiableAt (hWo.mem_nhds hyW)
      have hky := hk.differentiableAt (hWo.mem_nhds hyW)
      have hHy := hH.differentiableAt (hSo.mem_nhds hyS)
      exact (((hφy.mul (hq' y)).mul hky).sub (((hgy.mul (hq y)).mul hφ'y).mul hHy)).differentiableWithinAt
    have hGΦ : ∀ y ∈ B, y ∈ DM → G y * Φ y = Ψ y := by
      intro y hy hyDM
      have h1 := hgk y ⟨hyDM, (hball y hy).1⟩
      simp only [hG_def, hΦ_def, hΨ_def, hφq y, hφq' y, ← h1]
      ring
    have hGd : DifferentiableOn ℂ G W := fun y hy =>
      ((hg y hy).mul (hq y).differentiableWithinAt).mul (hq' y).differentiableWithinAt
    obtain ⟨z, hzB, hzZ⟩ := mem_closure_iff_nhds.mp hxZ B (ball_mem_nhds x hε)
    have hΨz : Ψ =ᶠ[𝓝 z] 0 := by
      have hzB' : ∀ᶠ y in 𝓝 z, y ∈ B := isOpen_ball.mem_nhds hzB
      have h1 : ∀ᶠ y in 𝓝 z, y ∈ B ∧ (y ∈ DM → A y → Φ y = 0) := hzB'.and hzZ
      filter_upwards [eventually_eventually_nhds.mpr h1] with y hy
      have hyB : y ∈ B := hy.self_of_nhds.1
      refine DivisorPairing.eq_of_eventually_dense (D := DM ∩ R) (E := univ)
        ⟨hDMo.inter (hRo x), hDMd.inter_of_isOpen_left (hR x) hDMo⟩ dense_univ
        ((hΨd y hyB).differentiableAt (isOpen_ball.mem_nhds hyB)).continuousAt
        continuousAt_const ?_
      filter_upwards [hy] with y' hy' hy'DR _
      have hΦ0 := hy'.2 hy'DR.1 (hBA y' hy'.1 hy'DR.2)
      rw [Pi.zero_apply, ← hGΦ y' hy'.1 hy'DR.1, hΦ0, mul_zero]
    have hΨ0 : EqOn Ψ 0 B :=
      eqOn_zero_of_convex_of_eventuallyEq_zero hΨd isOpen_ball (convex_ball x ε) hzB hΨz
    have hGne : ∃ s ∈ W, G s ≠ 0 := by
      obtain ⟨s, hsWR, hgs⟩ := exists_ne_zero_of_isOpen_subset hg hWo hWc.isPreconnected hgne
        (hWo.inter (hRo x)) inter_subset_left ((hR x).inter_open_nonempty W hWo ⟨x, hxW⟩)
      refine ⟨s, hsWR.1, ?_⟩
      exact mul_ne_zero (mul_ne_zero hgs (hq0 s fun p hp => (hsWR.2 p hp).1))
        (hq0' s fun p hp => (hsWR.2 p hp).2)
    set O : Set (Fin r → ℂ) := B ∩ DM ∩ R with hO_def
    have hOo : IsOpen O := (isOpen_ball.inter hDMo).inter (hRo x)
    have hOW : O ⊆ W := fun y hy => (hball y hy.1.1).1
    have hOcl := subset_closure_inter_ne_zero hGd hWo hWc.isPreconnected hGne hOo hOW
    have hΦO : ∀ y ∈ O ∩ {s | G s ≠ 0}, Φ y = 0 := by
      rintro y ⟨⟨⟨hyB, hyDM⟩, -⟩, hGy⟩
      have h1 := hGΦ y hyB hyDM
      rw [hΨ0 hyB, Pi.zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left hGy
    show ∀ᶠ y in 𝓝 x, y ∈ DM → A y → Φ y = 0
    filter_upwards [ball_mem_nhds x hε] with y hyB hyDM hyA
    have hyS : y ∈ S := (hball y hyB).2.1
    have hPc : ContinuousAt (fun ν => ∏ p ∈ N, L p (u p ν)) y :=
      tendsto_finsetProd N fun p hp =>
        ContinuousAt.comp (f := u p) (g := L p) (hyA p hp).1.continuousAt
          (hu p).continuous.continuousAt
    have hQc : ContinuousAt (fun ν => ∏ p ∈ N, L' p (u' p ν)) y :=
      tendsto_finsetProd N fun p hp =>
        ContinuousAt.comp (f := u' p) (g := L' p) (hyA p hp).2.continuousAt
          (hu' p).continuous.continuousAt
    have hMc : ContinuousAt M y := (hMd.differentiableAt (hDMo.mem_nhds hyDM)).continuousAt
    have hHc : ContinuousAt H y := (hH.differentiableAt (hSo.mem_nhds hyS)).continuousAt
    have hΦc : ContinuousAt Φ y := (hPc.mul hMc).sub (hQc.mul hHc)
    have hycl : y ∈ closure (O ∩ {s | G s ≠ 0}) := by
      have h1 : y ∈ closure O :=
        (hR x).open_subset_closure_inter (isOpen_ball.inter hDMo) ⟨hyB, hyDM⟩
      exact closure_minimal hOcl isClosed_closure h1
    refine DivisorPairing.eq_of_frequently_eq hΦc continuousAt_const ?_
    exact (mem_closure_iff_frequently.mp hycl).mono fun y' hy' => hΦO y' hy'
  have hSZ : S ⊆ Z := by
    obtain ⟨ν₀, hν₀V, hν₀S⟩ := hVS
    refine hSc.isPreconnected.subset_of_closure_inter_subset hZo ⟨ν₀, hν₀S, ?_⟩ hclos
    filter_upwards [(hVo.inter hSo).mem_nhds ⟨hν₀V, hν₀S⟩] with y hy hyDM hyA
    exact sub_eq_zero.mpr (hV y hy hyDM hyA)
  intro ν hνS hνDM hνA
  exact sub_eq_zero.mp ((hSZ hνS).self_of_nhds hνDM hνA)

/-- The points off all the root hyperplanes `n(νᵢ - νⱼ) = n(xᵢ - xⱼ)`, `(i, j) ∈ N(w)`, are
dense. -/
theorem dense_inversions_root_ne (n : ℕ) (hn : n ≠ 0) (w : Equiv.Perm (Fin r)) (x : Fin r → ℂ) :
    Dense {ν : Fin r → ℂ | ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r =>
        p.1 < p.2 ∧ w p.2 < w p.1),
      1 + (n : ℂ) * (ν p.1 - ν p.2) ≠ 1 + (n : ℂ) * (x p.1 - x p.2) ∧
        1 - (n : ℂ) * (ν p.1 - ν p.2) ≠ 1 - (n : ℂ) * (x p.1 - x p.2)} := by
  set N := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1)
  refine Dense.mono (s₁ := ⋂ p ∈ N,
      {ν : Fin r → ℂ | (n : ℂ) * (ν p.1 - ν p.2) ≠ (n : ℂ) * (x p.1 - x p.2)}) ?_ ?_
  · intro ν hν p hp
    have h := mem_iInter₂.mp hν p hp
    exact ⟨fun h' => h (by linear_combination h'), fun h' => h (by linear_combination -h')⟩
  refine dense_biInter_of_isOpen (fun p _ => ?_) N.countable_toSet (fun p hp => ?_)
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · have hp' := (Finset.mem_filter.mp hp).2.1
    exact DivisorPairing.dense_root_ne n hn hp'.ne _

/-- The function `ν ↦ ‖t‖^{-wν}` is entire. -/
theorem differentiable_inv_borelHeightCharacter {K : Type*} [Field K] [NumberField K]
    (w : Equiv.Perm (Fin r)) (t : Fin r → Ideles K) :
    Differentiable ℂ (fun ν : Fin r → ℂ => (borelHeightCharacter (fun k => ν (w⁻¹ k)) t)⁻¹) := by
  intro ν
  refine DifferentiableAt.inv ?_ (borelHeightCharacter_ne_zero _ t)
  simp only [borelHeightCharacter_eq_exp_sum]
  fun_prop

/-- **From normalized values to normalized coefficients.** Let `M` be meromorphic on `DM`, equal to
`‖t‖^{-wν} I(ν)` on the dominant cone, and let `Nv` be holomorphic on the strip with
`(∏ Λ(1 + z)) I(ν) = (∏ Λ'(1 - z)) Nv(ν)` on the dominant cone (where these values of the `Λ` are
analytic). Then `h(ν) = ‖t‖^{-wν} Nv(ν)` is holomorphic on the strip and
`(∏ Λ(1 + z)) M(ν) = (∏ Λ'(1 - z)) h(ν)` on the strip, on `DM`, where the `Λ` values are
analytic. -/
theorem exists_coefficient_of_normalized {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (hn : n ≠ 0) (l : Fin r → ℝ) (w : Equiv.Perm (Fin r)) (Λ Λ' : Fin r → Fin r → ℂ → ℂ)
    (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ)
    (hΛ' : ∀ i j : Fin r, i < j → MeromorphicOn (Λ' i j) univ)
    {M : (Fin r → ℂ) → ℂ} {DM : Set (Fin r → ℂ)} (hM : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) M DM)
    (I Nv : (Fin r → ℂ) → ℂ) (t : Fin r → Ideles K)
    (hMI : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      I ν = borelHeightCharacter (fun k => ν (w⁻¹ k)) t * M ν)
    (hNv : DifferentiableOn ℂ Nv {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1})
    (hNI : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
            AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * I ν =
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * Nv ν) :
    ∃ h : (Fin r → ℂ) → ℂ,
      DifferentiableOn ℂ h {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} ∧
      ∀ ν ∈ DM, (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
        (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
            AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M ν =
          (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h ν := by
  set N := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1) with hN
  set S := {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
    (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} with hS
  set V := {ν : Fin r → ℂ | IsKPEisensteinDominant (fun i => l i + (ν i).re)} with hV
  set E : (Fin r → ℂ) → ℂ := fun ν => (borelHeightCharacter (fun k => ν (w⁻¹ k)) t)⁻¹ with hE
  have hEd : Differentiable ℂ E := differentiable_inv_borelHeightCharacter w t
  refine ⟨fun ν => E ν * Nv ν, hEd.differentiableOn.mul hNv, ?_⟩
  have hSo : IsOpen S := NormalizedIntertwiningOperator.isOpen_strip n l
  have hSc : Convex ℝ S := NormalizedIntertwiningOperator.convex_strip n l
  have hVS : (V ∩ S).Nonempty :=
    ⟨fun k : Fin r => ((-(l k) - 2 * ((k : ℕ) : ℝ) : ℝ) : ℂ),
      NormalizedIntertwiningOperator.dominant_basePoint l,
      NormalizedIntertwiningOperator.mem_strip_of_dominant n
        (NormalizedIntertwiningOperator.dominant_basePoint l)⟩
  have hVo : IsOpen V := isOpen_setOf_isKPEisensteinDominant l
  have hVid : ∀ ν ∈ V ∩ S, ν ∈ DM →
      (∀ p ∈ N, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ N, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M ν =
        (∏ p ∈ N, Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * (E ν * Nv ν) := by
    rintro ν ⟨hνV, -⟩ - hνA
    have h1 := hNI ν hνV hνA
    rw [hMI ν hνV] at h1
    have hne := borelHeightCharacter_ne_zero (fun k => ν (w⁻¹ k)) t
    simp only [hE]
    field_simp
    linear_combination h1
  intro ν hνDM hνS hνA
  exact eq_of_eq_on_open (N := N) (L := fun p => Λ p.1 p.2) (L' := fun p => Λ' p.1 p.2)
    (u := fun p ν => 1 + (n : ℂ) * (ν p.1 - ν p.2))
    (u' := fun p ν => 1 - (n : ℂ) * (ν p.1 - ν p.2))
    (fun p => by fun_prop) (fun p => by fun_prop) (dense_inversions_root_ne n hn w)
    (fun p hp => hΛ p.1 p.2 (Finset.mem_filter.mp hp).2.1)
    (fun p hp => hΛ' p.1 p.2 (Finset.mem_filter.mp hp).2.1)
    hSo hSc hVo hVS hM (H := fun ν => E ν * Nv ν) (hEd.differentiableOn.mul hNv) hVid
    ν hνS hνDM hνA

end NormalizedCoefficient

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- The factorization of the continued intertwining integrals by the completed root L-function
ratios (`KPNormalizedIntertwiningCoefficientProperties`) follows from the existence of a family of
normalized intertwining operators (`KPNormalizedIntertwiningExistenceProperties`): for a family
`N` for `μ`, the flat family `F` through `f` (`flatBorelFamily`) and an Iwasawa diagonal `t` of
`g`, the normalized coefficient is `h(ν) = ‖t‖^{-wν} N w (F ν) g`. -/
theorem kpNormalizedIntertwiningCoefficientProperties_of_existence
    (hEx : KPNormalizedIntertwiningExistenceProperties D c hOpen hπ hA σ hσ ε) :
    KPNormalizedIntertwiningCoefficientProperties D c hOpen hπ hA σ hσ ε := by
  intro μ hμ ω l hω hl χ hχ Λ Λ' hΛ hΛ' w f hf M DM hM hMI g
  obtain ⟨N, hN⟩ := hEx μ hμ
  have hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f) :=
    isFlatBorelFamily_flatBorelFamily _ f
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g)
  obtain ⟨hNd, hNI⟩ := hN ω l hω hl χ hχ Λ Λ' hΛ hΛ' w f hf _ hF g
  let _ := D.adelicTopology
  exact NormalizedCoefficient.exists_coefficient_of_normalized n (NeZero.ne n) l w Λ Λ'
    (fun i j hij => (hΛ i j hij).1) (fun i j hij => (hΛ' i j hij).1) (hM g)
    (fun ν => borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
      w (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) g)
    (fun ν => N w (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) g) t
    (fun ν hν => hMI ν hν _ hF g t ht) hNd hNI

end Properties

/-- The factorization of every continuation of the Kazhdan–Patterson intertwining integrals by the
completed root L-function ratios follows from the existence of their normalized intertwining
operators. -/
theorem kpNormalizedIntertwiningCoefficientReduction :
    KPNormalizedIntertwiningCoefficientReduction.{u} := by
  intro hEx K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpNormalizedIntertwiningCoefficientProperties_of_existence _ c hOpen hπ _ _ _ ε
    (hEx K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson
