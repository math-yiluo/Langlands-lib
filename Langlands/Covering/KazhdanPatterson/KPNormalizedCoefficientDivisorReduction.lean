import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningOperatorStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingAbstract
import Langlands.Covering.GenuineBorelFlatFamilies
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-!
# The normalized coefficients on the root divisors from the normalized operators

This module proves `KPNormalizedCoefficientDivisorStatement` from the existence of a family of
normalized intertwining operators (`KPNormalizedIntertwiningExistenceStatement`) and the identity
`N (w s_α) = N w` of such families on the root divisors
(`KPNormalizedIntertwiningDivisorStatement`).

The step is a uniqueness property of normalized coefficients
(`IsKPNormalizedIntertwiningFamily.heightCharacter_mul_eq`): if `h` is holomorphic on the strip
`n⟨λ + Re ν, β⟩ > -1` and is a normalized coefficient of a continuation `M` of `M(w, ν) f` at `g`,
then `‖t‖^{wν} h(ν) = N w (F ν) g` on the whole strip, for every family `N` of normalized
operators, `F` the flat family through `f` and `t` an Iwasawa diagonal of `g`. Both sides agree on
a dense subset of the dominant region, hence on the dominant region by continuity, hence on the
convex strip by the identity theorem.
-/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal Topology

attribute [local instance] trivialCoefficientAction

universe u w

namespace NormalizedIntertwiningOperator

variable {r : ℕ}

/-- The strip `n((λ_m + Re ν_m) - (λ_k + Re ν_k)) < 1`, `k < m`, is open. -/
theorem isOpen_strip (n : ℕ) (l : Fin r → ℝ) :
    IsOpen {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} := by
  have h : {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} =
      ⋂ k : Fin r, ⋂ m : Fin r, ⋂ (_ : k < m),
        {ν : Fin r → ℂ | (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} := by
    ext ν
    simp
  rw [h]
  refine isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun m =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (by fun_prop) continuous_const

/-- The strip `n((λ_m + Re ν_m) - (λ_k + Re ν_k)) < 1`, `k < m`, is convex. -/
theorem convex_strip (n : ℕ) (l : Fin r → ℝ) :
    Convex ℝ {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} := by
  intro x hx y hy a b ha hb hab k m hkm
  have h1 := hx k m hkm
  have h2 := hy k m hkm
  have hre : ∀ q : Fin r, ((a • x + b • y) q).re = a * (x q).re + b * (y q).re := by
    intro q
    simp
  rw [hre m, hre k]
  obtain rfl : b = 1 - a := by linarith
  have e : (n : ℝ) * ((l m + (a * (x m).re + (1 - a) * (y m).re)) -
      (l k + (a * (x k).re + (1 - a) * (y k).re))) =
      a * ((n : ℝ) * ((l m + (x m).re) - (l k + (x k).re))) +
        (1 - a) * ((n : ℝ) * ((l m + (y m).re) - (l k + (y k).re))) := by ring
  rw [e]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simpa using h2
  · have h3 : a * ((n : ℝ) * ((l m + (x m).re) - (l k + (x k).re))) < a * 1 :=
      mul_lt_mul_of_pos_left h1 ha'
    have h4 : (1 - a) * ((n : ℝ) * ((l m + (y m).re) - (l k + (y k).re))) ≤ (1 - a) * 1 :=
      mul_le_mul_of_nonneg_left h2.le hb
    linarith

/-- The dominance condition `λ + Re ν - ρ` in the open dominant chamber is an open condition
on `ν`. -/
theorem eventually_dominant {l : Fin r → ℝ} {ν : Fin r → ℂ}
    (h : IsKPEisensteinDominant (fun i => l i + (ν i).re)) :
    ∀ᶠ μ in 𝓝 ν, IsKPEisensteinDominant (fun i => l i + (μ i).re) := by
  have h' : ∀ i j : Fin r, j.val = i.val + 1 → 1 < (l i + (ν i).re) - (l j + (ν j).re) := h
  show ∀ᶠ μ in 𝓝 ν, ∀ i j : Fin r, j.val = i.val + 1 → 1 < (l i + (μ i).re) - (l j + (μ j).re)
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hij : j.val = i.val + 1
  · have hc : Continuous fun μ : Fin r → ℂ => (l i + (μ i).re) - (l j + (μ j).re) := by
      fun_prop
    exact (continuousAt_const.eventually_lt hc.continuousAt (h' i j hij)).mono
      fun μ hμ _ => hμ
  · exact Filter.Eventually.of_forall fun μ hμ => absurd hμ hij

/-- A point with `λ + Re ν - ρ` in the open dominant chamber lies in the strip
`n((λ_m + Re ν_m) - (λ_k + Re ν_k)) < 1`, `k < m`. -/
theorem mem_strip_of_dominant (n : ℕ) {l : Fin r → ℝ} {ν : Fin r → ℂ}
    (h : IsKPEisensteinDominant (fun i => l i + (ν i).re)) :
    ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1 := by
  have h' : ∀ i j : Fin r, j.val = i.val + 1 → 1 < (l i + (ν i).re) - (l j + (ν j).re) := h
  have hstep : ∀ d : ℕ, ∀ k m : Fin r, m.val = k.val + d + 1 →
      (l m + (ν m).re) < (l k + (ν k).re) := by
    intro d
    induction d with
    | zero =>
      intro k m hkm
      have := h' k m (by omega)
      linarith
    | succ d ih =>
      intro k m hkm
      have hm' : k.val + d + 1 < r := by omega
      have h1 := ih k ⟨k.val + d + 1, hm'⟩ rfl
      have h2 := h' ⟨k.val + d + 1, hm'⟩ m (by simp; omega)
      linarith
  intro k m hkm
  have hlt := hstep (m.val - k.val - 1) k m (by have := Fin.lt_def.1 hkm; omega)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hn (by linarith)
  linarith

/-- The point `ν₀` with `λₖ + Re ν₀ₖ = -2k` has `λ + Re ν₀ - ρ` in the open dominant chamber. -/
theorem dominant_basePoint (l : Fin r → ℝ) :
    IsKPEisensteinDominant
      (fun i => l i + ((fun k : Fin r => ((-(l k) - 2 * ((k : ℕ) : ℝ) : ℝ) : ℂ)) i).re) := by
  intro i j hij
  simp only [Complex.ofReal_re]
  have : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by rw [hij]; push_cast; ring
  linarith

/-- Let `N` be a finite set of positive roots and `Λ p`, `Λ' p` (`p ∈ N`) meromorphic functions
on `ℂ` that do not vanish identically near any point. Then the set of `ν` at which, for every
`p ∈ N`, `Λ p` is analytic at `1 + n(ν p.1 - ν p.2)` and `Λ' p` is analytic and nonzero at
`1 - n(ν p.1 - ν p.2)`, is dense. -/
theorem dense_regular (n : ℕ) [NeZero n] (N : Finset (Fin r × Fin r))
    (hN : ∀ p ∈ N, p.1 < p.2) (Λ Λ' : Fin r → Fin r → ℂ → ℂ)
    (hΛ : ∀ p ∈ N, MeromorphicOn (Λ p.1 p.2) Set.univ ∧
      ∀ a, ¬ ∀ᶠ s in 𝓝[≠] a, Λ p.1 p.2 s = 0)
    (hΛ' : ∀ p ∈ N, MeromorphicOn (Λ' p.1 p.2) Set.univ ∧
      ∀ a, ¬ ∀ᶠ s in 𝓝[≠] a, Λ' p.1 p.2 s = 0) :
    Dense {ν : Fin r → ℂ | ∀ p ∈ N, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
      AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2)) ∧
      Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2)) ≠ 0} := by
  intro x
  set v := NormalizedConstantTerm.genericDirection r
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ p ∈ N,
      AnalyticAt ℂ (Λ p.1 p.2) (1 + n * ((x + t • v) p.1 - (x + t • v) p.2)) ∧
      AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * ((x + t • v) p.1 - (x + t • v) p.2)) ∧
      Λ' p.1 p.2 (1 - n * ((x + t • v) p.1 - (x + t • v) p.2)) ≠ 0 := by
    refine (Filter.eventually_all_finset N).2 fun p hp => ?_
    have hp12 : p.1 ≠ p.2 := (hN p hp).ne
    have h1 := NormalizedConstantTerm.eventually_root_line n p x v
      (NormalizedConstantTerm.genericDirection_sub_ne_zero n (NeZero.ne n) hp12) 1
      (hΛ p hp).1 (hΛ p hp).2
    have h2 := NormalizedConstantTerm.eventually_root_line n p.swap x v
      (NormalizedConstantTerm.genericDirection_sub_ne_zero n (NeZero.ne n) hp12.symm) 1
      (hΛ' p hp).1 (hΛ' p hp).2
    filter_upwards [h1, h2] with t ht1 ht2
    have e : (1 : ℂ) + n * ((x + t • v) p.swap.1 - (x + t • v) p.swap.2) =
        1 - n * ((x + t • v) p.1 - (x + t • v) p.2) := by
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    rw [e] at ht2
    exact ⟨ht1.1, ht2.1, ht2.2⟩
  have ht : Tendsto (fun t : ℂ => x + t • v) (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
    have h0 : Tendsto (fun t : ℂ => x + t • v) (𝓝 0) (𝓝 (x + (0 : ℂ) • v)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht hev

end NormalizedIntertwiningOperator

open NormalizedIntertwiningOperator

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ}

/-- **Uniqueness of normalized coefficients.** Let `N` be a family of normalized intertwining
operators for `μ`, `ω`, `λ`, `χ`, `Λ`, `Λ'` as in `IsKPNormalizedIntertwiningFamily`, `w` a
permutation, `f ∈ 𝓕₀(ω)`, `F` the flat family through `f`, `g` a point with Iwasawa diagonal `t`
and `M` a function meromorphic in `ν` with domain of holomorphy `DM` (at `g`) such that
`I_w(F ν)(g) = ‖t‖^{wν} M ν g` where `λ + Re ν - ρ` is dominant. If `h` is holomorphic on the
strip `n⟨λ + Re ν, β⟩ > -1` and
`(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) M ν g = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) h ν` at the points of `DM`
in the strip where these values of `Λ_α`, `Λ'_α` are analytic, then `‖t‖^{wν} h ν = N w (F ν) g`
on the whole strip. -/
theorem IsKPNormalizedIntertwiningFamily.heightCharacter_mul_eq
    {μ : @Measure (Adeles K) (borel (Adeles K))}
    {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {Λ Λ' : Fin r → Fin r → ℂ → ℂ}
    (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (hΛ' : ∀ i j : Fin r, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j))
    (w : Equiv.Perm (Fin r)) {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    (g : D.cocycle.Extension) (t : Fin r → Ideles K)
    {M : (Fin r → ℂ) → D.cocycle.Extension → ℂ} {DM : Set (Fin r → ℂ)}
    (hM : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) DM)
    (hMI : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      letI := D.adelicTopology
      borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
          w (F ν) g =
        borelHeightCharacter (fun k => ν (w⁻¹ k)) t * M ν g)
    {h : (Fin r → ℂ) → ℂ}
    (hh : DifferentiableOn ℂ h {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1})
    (hcoef : ∀ ν ∈ DM,
      (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
      (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
        AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
          AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M ν g =
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h ν) :
    ∀ ν : Fin r → ℂ,
      (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
      borelHeightCharacter (fun k => ν (w⁻¹ k)) t * h ν = N w (F ν) g := by
  classical
  set S := {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
    (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} with hS
  set Nw := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1) with hNw
  obtain ⟨hHd, hHI⟩ := hN ω l hω hl χ hχ Λ Λ' hΛ hΛ' w f hf F hF g
  have hSo : IsOpen S := isOpen_strip n l
  have hHt : Differentiable ℂ
      (fun ν : Fin r → ℂ => borelHeightCharacter (fun k => ν (w⁻¹ k)) t) :=
    (differentiable_borelHeightCharacter t).comp
      (differentiable_pi.2 fun k => differentiable_apply (w⁻¹ k))
  have hNpos : ∀ p ∈ Nw, p.1 < p.2 := fun p hp => (Finset.mem_filter.1 hp).2.1
  have hdense := dense_regular n Nw hNpos Λ Λ'
    (fun p hp => ⟨(hΛ p.1 p.2 (hNpos p hp)).1,
      (hΛ p.1 p.2 (hNpos p hp)).not_eventually_eq_zero⟩)
    (fun p hp => ⟨(hΛ' p.1 p.2 (hNpos p hp)).1,
      (hΛ' p.1 p.2 (hNpos p hp)).not_eventually_eq_zero⟩)
  -- the identity on the dominant region
  have hdom : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      borelHeightCharacter (fun k => ν (w⁻¹ k)) t * h ν = N w (F ν) g := by
    intro ν hν
    have hνS : ν ∈ S := mem_strip_of_dominant n hν
    refine DivisorPairing.eq_of_eventually_dense ⟨hM.1, hM.2.1⟩ hdense
      ((hHt ν).continuousAt.mul (hh.differentiableAt (hSo.mem_nhds hνS)).continuousAt)
      (hHd.differentiableAt (hSo.mem_nhds hνS)).continuousAt ?_
    filter_upwards [eventually_dominant hν] with y hy hyD hyG
    have hyS : y ∈ S := mem_strip_of_dominant n hy
    have han : ∀ p ∈ Nw, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (y p.1 - y p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (y p.1 - y p.2)) :=
      fun p hp => ⟨(hyG p hp).1, (hyG p hp).2.1⟩
    have hP' : (∏ p ∈ Nw, Λ' p.1 p.2 (1 - n * (y p.1 - y p.2))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => (hyG p hp).2.2
    have e1 := hHI y hy han
    have e2 := hcoef y hyD hyS han
    have e3 := hMI y hy
    apply mul_left_cancel₀ hP'
    rw [Pi.mul_apply, ← e1, e3]
    linear_combination (-(borelHeightCharacter (fun k => y (w⁻¹ k)) t)) * e2
  -- the identity theorem on the convex strip
  have hfan : AnalyticOnNhd ℂ
      (fun ν => borelHeightCharacter (fun k => ν (w⁻¹ k)) t * h ν - N w (F ν) g) S :=
    Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn hSo
      ((hHt.differentiableOn.mul hh).sub hHd)
  have hν₀ := dominant_basePoint l
  have hzero := hfan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_strip n l).isPreconnected (mem_strip_of_dominant n hν₀) (by
      filter_upwards [eventually_dominant hν₀] with y hy
      show borelHeightCharacter (fun k => y (w⁻¹ k)) t * h y - N w (F y) g = 0
      rw [hdom y hy, sub_self])
  intro ν hν
  have := hzero hν
  simpa [sub_eq_zero] using this

/-- The normalized coefficients of `w` and `w s_α` on the root divisors
(`KPNormalizedCoefficientDivisorProperties`) follow from the existence of a family of normalized
intertwining operators (`KPNormalizedIntertwiningExistenceProperties`) and the identity
`N (w s_α) = N w` of such families on the root divisors
(`KPNormalizedIntertwiningDivisorProperties`). -/
theorem kpNormalizedCoefficientDivisorProperties_of_operators
    (hEx : KPNormalizedIntertwiningExistenceProperties D c hOpen hπ hA σ hσ ε)
    (hDiv : KPNormalizedIntertwiningDivisorProperties D c hOpen hπ hA σ hσ ε) :
    KPNormalizedCoefficientDivisorProperties D c hOpen hπ hA σ hσ ε := by
  intro μ hμ ω l hω hl χ hχ Λ Λ' hΛ hΛ' i j hij w f hf M₁ M₂ D₁ D₂ hM₁ hM₂ hMI₁ hMI₂ g t ht
    h₁ h₂ hh₁ hh₂ hc₁ hc₂ ν hν hdiv
  obtain ⟨N, hN⟩ := hEx μ hμ
  have hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f) :=
    isFlatBorelFamily_flatBorelFamily _ f
  have e₁ := hN.heightCharacter_mul_eq hω hl hχ hΛ hΛ' w hf hF g t (hM₁ g)
    (fun ν hν => hMI₁ ν hν _ hF g t ht) hh₁ hc₁ ν hν
  have e₂ := hN.heightCharacter_mul_eq hω hl hχ hΛ hΛ' (w * Equiv.swap i j) hf hF g t (hM₂ g)
    (fun ν hν => hMI₂ ν hν _ hF g t ht) hh₂ hc₂ ν hν
  have e₃ := hDiv μ hμ N hN ω l hω hl i j hij (χ i j) (hχ i j hij) w f hf _ hF ν hν hdiv
  rw [e₁, e₂, e₃]

end Properties

/-- The normalized intertwining coefficients of Kazhdan and Patterson on the root divisors
(`KPNormalizedCoefficientDivisorStatement`) follow from the existence of their normalized
intertwining operators (`KPNormalizedIntertwiningExistenceStatement`) and the identity
`N (w s_α) = N w` of these operators on the root divisors
(`KPNormalizedIntertwiningDivisorStatement`). -/
theorem kpNormalizedCoefficientDivisorStatement_of_operators
    (hEx : KPNormalizedIntertwiningExistenceStatement.{u})
    (hDiv : KPNormalizedIntertwiningDivisorStatement.{u}) :
    KPNormalizedCoefficientDivisorStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpNormalizedCoefficientDivisorProperties_of_operators
    (hEx K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hDiv K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson
