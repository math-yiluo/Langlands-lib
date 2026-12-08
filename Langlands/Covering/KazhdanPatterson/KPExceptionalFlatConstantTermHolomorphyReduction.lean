import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingFactor
import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Covering.AdeleCovolumeHaar
import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Analysis.Meromorphic.IdentityTheorem

/-!
# The flat constant-term holomorphy at an exceptional point from the normalized intertwining integrals

`KPExceptionalFlatConstantTermHolomorphyStatement` asserts that, at an exceptional point of
Kazhdan and Patterson, every meromorphic continuation `ψ` of the Borel constant term of the
Eisenstein series of the flat family through a section `f`, multiplied by
`C ν = (∏_{i<j} Λ_{ij}(n(νᵢ - νⱼ)))⁻¹`, agrees near `0` with a holomorphic function `H`, on a
neighbourhood of `0` independent of the point `g`.

This module derives it from two statements of the Library:

* `KPNormalizedIntertwiningHolomorphyStatement`: near every point of the closed positive chamber,
  in particular near the exceptional point `ν = 0`, every continuation `M(w, ν) f` of the
  intertwining integral is `∏_{α ∈ N(w)} Λ_α(z_α) / Λ_α(1 + z_α)` times a holomorphic function, on
  a neighbourhood independent of `g`;
* `KPCoverSmoothSectionsStatement` (Bernstein–Lapid, Theorem 2.3), of which only the meromorphic
  continuation `KPCoverSmoothIntertwiningMeromorphicContinuation` of the intertwining integrals is
  used.

`kpExceptionalFlatConstantTermHolomorphyProperties_of_normalizedIntertwining` is the argument for
the cover given by `D`, with the continuations of the intertwining integrals as a hypothesis, and
`kpExceptionalFlatConstantTermHolomorphyReduction` proves the implication
`KPExceptionalFlatConstantTermHolomorphyReductionStatement` for the Hilbert-symbol cover. Two
facts on completed Hecke L-functions are proved on the way: a completed L-function whose character
has absolute value a power of the idele norm has finite order at every point
(`HeckeCharacter.IsCompletedLFunction.meromorphicOrderAt_ne_top`), and for a positive power its
reciprocal at `1 + s` is holomorphic near `s = 0`
(`HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_one_add`).
-/

noncomputable section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped Manifold NNReal

universe u w

/-! ### Completed Hecke L-functions -/

namespace Langlands.Global.HeckeCharacter

open NumberField

variable {K : Type u} [Field K] [NumberField K]

/-- A completed L-function of a Hecke character `χ` with `‖χ‖ = ‖·‖^k` has finite order at every
point: it does not vanish identically near any point. Otherwise it would vanish near every point,
by the connectedness of `ℂ`, while on the half-plane `1 < k + Re s` it is the reciprocal of a
holomorphic function wherever it is holomorphic. -/
theorem IsCompletedLFunction.meromorphicOrderAt_ne_top {χ : HeckeCharacter K} {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) {k : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ k)
    (s₀ : ℂ) : meromorphicOrderAt Λ s₀ ≠ ⊤ := by
  intro htop
  have hβ := HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles hχ
  obtain ⟨D, -, hid⟩ := hΛ.exists_mul_mul_eq_one hβ
  have hmer : MeromorphicOn Λ univ := hΛ.1
  set s₁ : ℂ := ((2 - k : ℝ) : ℂ)
  have htop₁ : meromorphicOrderAt Λ s₁ = ⊤ :=
    hmer.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ s₀)
      (mem_univ s₁) htop
  have h0 : ∀ᶠ s in 𝓝[≠] s₁, Λ s = 0 := meromorphicOrderAt_eq_top_iff.mp htop₁
  have han : ∀ᶠ s in 𝓝[≠] s₁, AnalyticAt ℂ Λ s := (hmer s₁ (mem_univ _)).eventually_analyticAt
  have hH : IsOpen {s : ℂ | 1 < k + s.re} :=
    isOpen_lt continuous_const (continuous_const.add Complex.continuous_re)
  have hs₁ : s₁ ∈ {s : ℂ | 1 < k + s.re} := by
    simp only [mem_ofPred_eq, s₁, Complex.ofReal_re]
    linarith
  have hhalf : ∀ᶠ s in 𝓝[≠] s₁, 1 < k + s.re := nhdsWithin_le_nhds (hH.mem_nhds hs₁)
  obtain ⟨s, hs0, hsa, hsh⟩ := (h0.and (han.and hhalf)).exists
  have h1 := hid s hsh hsa
  rw [hs0, zero_mul] at h1
  exact zero_ne_one h1

/-- A completed L-function of a Hecke character `χ` with `‖χ‖ = ‖·‖^k` does not vanish on a
punctured neighbourhood of any point. -/
theorem IsCompletedLFunction.eventually_ne_zero {χ : HeckeCharacter K} {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) {k : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ k)
    (s₀ : ℂ) : ∀ᶠ s in 𝓝[≠] s₀, Λ s ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hΛ.1 s₀ (mem_univ s₀))).mp
    (hΛ.meromorphicOrderAt_ne_top hχ s₀)

/-- For a Hecke character `χ` with `‖χ‖ = ‖·‖^k`, `k > 0`, the reciprocal of its completed
L-function at `1 + s` agrees near `s = 0` with a function holomorphic at `0`, wherever `Λ` is
holomorphic at `1 + s`; at these points `Λ (1 + s)` does not vanish. The point `1` lies in the
half-plane `1 < k + Re s` of absolute convergence of the Euler product. -/
theorem IsCompletedLFunction.exists_analyticAt_inv_one_add {χ : HeckeCharacter K} {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) {k : ℝ} (hk : 0 < k)
    (hχ : ∀ x : Ideles K,
      ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ k) :
    ∃ d : ℂ → ℂ, AnalyticAt ℂ d 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticAt ℂ Λ (1 + s) →
        Λ (1 + s) ≠ 0 ∧ d s = (Λ (1 + s))⁻¹ := by
  have hβ := HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles hχ
  obtain ⟨D, hD, hid⟩ := hΛ.exists_mul_mul_eq_one hβ
  have hH : IsOpen {s : ℂ | 1 < k + s.re} :=
    isOpen_lt continuous_const (continuous_const.add Complex.continuous_re)
  have hlin : Continuous (fun s : ℂ => 1 + s) := continuous_const.add continuous_id
  have h1 : (1 : ℂ) + 0 ∈ {s : ℂ | 1 < k + s.re} := by
    simp only [add_zero, mem_ofPred_eq, Complex.one_re]
    linarith
  have hlinA : AnalyticAt ℂ (fun s : ℂ => 1 + s) 0 := analyticAt_const.add analyticAt_id
  refine ⟨fun s => D (1 + s) * HeckeEulerProduct.inverseEulerProduct χ (1 + s), ?_, ?_⟩
  · have hQ : AnalyticAt ℂ (HeckeEulerProduct.inverseEulerProduct χ) (1 + 0) :=
      (HeckeEulerProduct.differentiableOn_inverseEulerProduct hβ).analyticAt (hH.mem_nhds h1)
    exact ((hD.analyticAt (1 + 0)).comp hlinA).mul (hQ.comp hlinA)
  · have hmem : {s : ℂ | 1 < k + (1 + s).re} ∈ 𝓝 (0 : ℂ) :=
      (hH.preimage hlin).mem_nhds h1
    filter_upwards [hmem] with s hs hΛs
    have h := hid (1 + s) hs hΛs
    exact ⟨left_ne_zero_of_mul_eq_one h, (inv_eq_of_mul_eq_one_right h).symm⟩

end Langlands.Global.HeckeCharacter

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear NumberField
open Langlands.Analysis.Meromorphic KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-! ### Analysis on `ℂʳ` -/

section Analysis

/-- An entire scalar function is meromorphic with domain of holomorphy the whole space. -/
theorem isMeromorphicOn_univ_of_differentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} (hf : Differentiable ℂ f) :
    IsMeromorphicOn 𝓘(ℂ, E) f univ :=
  isMeromorphicOn_iff.mpr ⟨isOpen_univ, dense_univ, hf.differentiableOn, fun s₀ =>
    ⟨univ, isOpen_univ, isConnected_univ, mem_univ s₀, fun _ => 1, f, differentiableOn_const 1,
      ⟨s₀, mem_univ s₀, one_ne_zero⟩, hf.differentiableOn, fun s _ => one_mul (f s)⟩⟩

/-- The parameters `ν ∈ ℂʳ` with pairwise distinct coordinates form an open set. -/
theorem isOpen_setOf_pairwise_ne (r : ℕ) :
    IsOpen {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → ν i ≠ ν j} := by
  have hset : {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → ν i ≠ ν j} =
      ⋂ i : Fin r, ⋂ j : Fin r, {ν : Fin r → ℂ | i < j → ν i ≠ ν j} := by
    ext ν
    simp only [mem_ofPred_eq, mem_iInter]
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, forall_const]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  · simp only [hij, false_implies, ofPred_true, isOpen_univ]

/-- The parameters `ν ∈ ℂʳ` with pairwise distinct coordinates form a dense set: near every `x`,
the points `x + z • (0, 1, …, r - 1)` have distinct coordinates for all small `z ≠ 0`. -/
theorem dense_setOf_pairwise_ne (r : ℕ) :
    Dense {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → ν i ≠ ν j} := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hx⟩
  let v : Fin r → ℂ := fun i => (i.val : ℂ)
  have hc : Continuous (fun z : ℂ => x + z • v) := by fun_prop
  have hO' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x + z • v ∈ O := by
    have h : Tendsto (fun z : ℂ => x + z • v) (𝓝 0) (𝓝 x) := by
      simpa using hc.tendsto (0 : ℂ)
    exact nhdsWithin_le_nhds (h.eventually (hO.mem_nhds hx))
  have hpair : ∀ i j : Fin r, ∀ᶠ z in 𝓝[≠] (0 : ℂ), i < j → (x + z • v) i ≠ (x + z • v) j := by
    intro i j
    by_cases hij : i < j
    · have hv : v i ≠ v j := by
        simp only [v, ne_eq, Nat.cast_inj]
        exact Fin.val_ne_of_ne (ne_of_lt hij)
      by_cases hxij : x i = x j
      · filter_upwards [self_mem_nhdsWithin] with z hz _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxij, ne_eq, add_right_inj,
          mul_eq_mul_left_iff, not_or]
        exact ⟨hv, hz⟩
      · have hcont : Continuous (fun z : ℂ => (x + z • v) i - (x + z • v) j) := by fun_prop
        have h0 : (fun z : ℂ => (x + z • v) i - (x + z • v) j) 0 ≠ 0 := by
          simpa [sub_eq_zero] using hxij
        have hev := hcont.continuousAt.eventually_ne h0
        filter_upwards [nhdsWithin_le_nhds hev] with z hz _
        exact sub_ne_zero.mp hz
    · exact Eventually.of_forall fun z h => absurd h hij
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j : Fin r, i < j → (x + z • v) i ≠ (x + z • v) j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hpair i j
  obtain ⟨z, hzO, hzD⟩ := (hO'.and hall).exists
  exact ⟨x + z • v, hzO, hzD⟩

/-- The algebra of a normalized Weyl term. Let `Inv ⊆ Pos`, let `a q ≠ 0` for `q ∈ Pos` and
`b q ≠ 0` for `q ∈ Inv`, and let `c = a⁻¹` on `Pos` and `d = b⁻¹` on `Inv`. If
`(∏_{Inv} b) G = (∏_{Inv} a) h`, then `(∏_{Pos} a)⁻¹ G = (∏_{Pos \ Inv} c) (∏_{Inv} d) h`. -/
theorem inv_prod_mul_eq_of_mul_eq {ι : Type*} [DecidableEq ι] {Pos Inv : Finset ι}
    (hInv : Inv ⊆ Pos) {a b c d : ι → ℂ} {G h : ℂ} (ha : ∀ q ∈ Pos, a q ≠ 0)
    (hb : ∀ q ∈ Inv, b q ≠ 0) (hc : ∀ q ∈ Pos, c q = (a q)⁻¹) (hd : ∀ q ∈ Inv, d q = (b q)⁻¹)
    (hrel : (∏ q ∈ Inv, b q) * G = (∏ q ∈ Inv, a q) * h) :
    (∏ q ∈ Pos, a q)⁻¹ * G = ((∏ q ∈ Pos \ Inv, c q) * ∏ q ∈ Inv, d q) * h := by
  have hA₁ : ∏ q ∈ Pos \ Inv, a q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => ha q (Finset.mem_sdiff.mp hq).1
  have hA₂ : ∏ q ∈ Inv, a q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => ha q (hInv hq)
  have hB : ∏ q ∈ Inv, b q ≠ 0 := Finset.prod_ne_zero_iff.mpr hb
  have hcprod : ∏ q ∈ Pos \ Inv, c q = (∏ q ∈ Pos \ Inv, a q)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun q hq => hc q (Finset.mem_sdiff.mp hq).1
  have hdprod : ∏ q ∈ Inv, d q = (∏ q ∈ Inv, b q)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl hd
  have hG : G = (∏ q ∈ Inv, b q)⁻¹ * ((∏ q ∈ Inv, a q) * h) := by
    rw [← hrel, ← mul_assoc, inv_mul_cancel₀ hB, one_mul]
  rw [← Finset.prod_sdiff hInv, hcprod, hdprod, hG]
  field_simp

end Analysis

/-! ### The cover given by `D` -/

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- **The flat constant-term holomorphy from the normalized intertwining integrals.** For a finite
coefficient group and a Haar measure `μ` on `𝔸_K` of covolume one, suppose that the intertwining
integrals of the cover satisfy `KPNormalizedIntertwiningHolomorphyProperties`, and that for every
quasicharacter `ω` with real exponent, every permutation `w` and every `f ∈ 𝓕₀(ω)` the integral
`I_w (F ν) g` of the flat family `F` through `f` has a continuation `M(w, ν) f` for `Re ν`
sufficiently regular, meromorphic in `ν` at every `g` with one domain of holomorphy. Then the cover
satisfies `KPExceptionalFlatConstantTermHolomorphyProperties`. -/
theorem kpExceptionalFlatConstantTermHolomorphyProperties_of_normalizedIntertwining [Finite A]
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
    (hNorm : KPNormalizedIntertwiningHolomorphyProperties D c hOpen hπ hA σ hσ ε)
    (hCont : ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      ∀ (w : Equiv.Perm (Fin r)), ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∃ (M : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (U : Set (Fin r → ℂ)),
          (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) U) ∧
          letI := D.adelicTopology
          IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D)
            (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w)
            w f M) :
    KPExceptionalFlatConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε := by
  intro ω l hω hl hexc χ hχ Λ hΛ C hC hCν f hf
  let := D.adelicTopology
  set p := kpNumberFieldAdelicProjection D with hp
  set F := flatBorelFamily p f with hFdef
  have hF : IsFlatBorelFamily p f F := isFlatBorelFamily_flatBorelFamily p f
  set Dc := kpEisensteinConvergenceSet l with hDc
  set Pos : Finset (Fin r × Fin r) := Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2)
    with hPos
  set Inv : Equiv.Perm (Fin r) → Finset (Fin r × Fin r) := fun w =>
    Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2 ∧ w q.2 < w q.1) with hInv
  have hInvPos : ∀ w, Inv w ⊆ Pos := fun w q hq =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2.1⟩
  set z : Fin r × Fin r → (Fin r → ℂ) → ℂ := fun q ν => (n : ℂ) * (ν q.1 - ν q.2) with hz
  have hzA : ∀ q ν, AnalyticAt ℂ (z q) ν := by
    intro q ν
    have hi : AnalyticAt ℂ (fun ν : Fin r → ℂ => ν q.1) ν :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) q.1).analyticAt ν
    have hj : AnalyticAt ℂ (fun ν : Fin r → ℂ => ν q.2) ν :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) q.2).analyticAt ν
    exact analyticAt_const.mul (hi.sub hj)
  have hzt : ∀ q, Tendsto (z q) (𝓝 0) (𝓝 0) := by
    intro q
    have h := (hzA q 0).continuousAt.tendsto
    simpa [z] using h
  -- Step 1: continuations of the intertwining integrals, glued with the convergent integrals on
  -- the chamber of convergence.
  choose M U hMmer hMcont using fun w => hCont ω l hω hl w f hf
  set G : Equiv.Perm (Fin r) → (Fin r → ℂ) → D.cocycle.Extension → ℂ := fun w =>
    kpChamberGlue l (fun ν => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν) (M w)
    with hGdef
  have hGmer : ∀ w g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => G w ν g) (U w ∪ Dc) := fun w =>
    (isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ hω hl hf
      hF w (hMcont w) (hMmer w)).2
  have hGrel : ∀ (w : Equiv.Perm (Fin r)) (ν : Fin r → ℂ),
      IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ F' : (Fin r → ℂ) → D.cocycle.Extension → ℂ, IsFlatBorelFamily p f F' →
      ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w
            (F' ν) g =
          borelHeightCharacter (fun i => ν (w⁻¹ i)) t * G w ν g := by
    intro w ν hν F' hF' g t ht
    rw [hF'.eq_flatBorelFamily]
    have hνD : ν ∈ Dc := hν
    simp only [hGdef]
    rw [kpChamberGlue_of_mem l _ _ hνD]
    exact borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w _ ν ht
  -- Step 2: the normalized intertwining integrals near the exceptional point `0`, which lies in
  -- the closed positive chamber.
  have h0 : ∀ i j : Fin r, i < j →
      l j + ((0 : Fin r → ℂ) j).re ≤ l i + ((0 : Fin r → ℂ) i).re := by
    intro i j hij
    have h := hexc.natCast_mul_sub_eq hl hij.le
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
    have hji : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
    simp only [Pi.zero_apply, Complex.zero_re, add_zero]
    by_contra hlt
    replace hlt := not_le.mp hlt
    have : (n : ℝ) * (l i - l j) < 0 := mul_neg_of_pos_of_neg hn (by linarith)
    linarith
  choose W hW hWh using fun w =>
    hNorm μ hμ ω l hω hl χ hχ Λ hΛ w f hf (G w) (U w ∪ Dc) (hGmer w) (hGrel w) 0 h0
  choose h hhd hhrel using hWh
  -- Step 3: holomorphic reciprocals of the completed L-functions near `0` and `1`.
  have hcd : ∀ q : Fin r × Fin r, ∃ cd : (ℂ → ℂ) × (ℂ → ℂ), q.1 < q.2 →
      AnalyticAt ℂ cd.1 0 ∧ AnalyticAt ℂ cd.2 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ),
        (AnalyticAt ℂ (Λ q.1 q.2) s → cd.1 s = (Λ q.1 q.2 s)⁻¹) ∧
        (AnalyticAt ℂ (Λ q.1 q.2) (1 + s) →
          Λ q.1 q.2 (1 + s) ≠ 0 ∧ cd.2 s = (Λ q.1 q.2 (1 + s))⁻¹) ∧
        (s ≠ 0 → AnalyticAt ℂ (Λ q.1 q.2) s ∧ Λ q.1 q.2 s ≠ 0 ∧
          AnalyticAt ℂ (Λ q.1 q.2) (1 + s)) := by
    intro q
    by_cases hq : q.1 < q.2
    · have hnorm := hexc.norm_rootCharacter hl hq (hχ _ _ hq)
      have hk : (0 : ℝ) < (q.2.val : ℝ) - q.1.val := by
        have : (q.1.val : ℝ) < q.2.val := by exact_mod_cast Fin.lt_def.mp hq
        linarith
      obtain ⟨cfun, hcA, hcE⟩ :=
        hexc.exists_analyticAt_inv_completedLFunction hl hq (hχ _ _ hq) (hΛ _ _ hq)
      obtain ⟨dfun, hdA, hdE⟩ := (hΛ _ _ hq).exists_analyticAt_inv_one_add hk hnorm
      refine ⟨(cfun, dfun), fun _ => ⟨hcA, hdA, ?_⟩⟩
      have hmer : MeromorphicOn (Λ q.1 q.2) univ := (hΛ _ _ hq).1
      have han0 : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → AnalyticAt ℂ (Λ q.1 q.2) s :=
        eventually_nhdsWithin_iff.mp (hmer 0 (mem_univ 0)).eventually_analyticAt
      have hne0 : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → Λ q.1 q.2 s ≠ 0 :=
        eventually_nhdsWithin_iff.mp ((hΛ _ _ hq).eventually_ne_zero hnorm 0)
      have han1 : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → AnalyticAt ℂ (Λ q.1 q.2) (1 + s) := by
        have h1 : ∀ᶠ y in 𝓝 (1 : ℂ), y ≠ 1 → AnalyticAt ℂ (Λ q.1 q.2) y :=
          eventually_nhdsWithin_iff.mp (hmer 1 (mem_univ 1)).eventually_analyticAt
        have ht : Tendsto (fun s : ℂ => 1 + s) (𝓝 0) (𝓝 1) := by
          have hct : Continuous (fun s : ℂ => 1 + s) := continuous_const.add continuous_id
          simpa using hct.tendsto (0 : ℂ)
        filter_upwards [ht.eventually h1] with s hs hs0
        exact hs (by simpa using hs0)
      filter_upwards [hcE, hdE, han0, hne0, han1] with s h1 h2 h3 h4 h5
      exact ⟨h1, h2, fun hs => ⟨h3 hs, h4 hs, h5 hs⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hq⟩
  choose cd hcd using hcd
  set cf : Fin r × Fin r → ℂ → ℂ := fun q => (cd q).1 with hcf
  set df : Fin r × Fin r → ℂ → ℂ := fun q => (cd q).2 with hdf
  -- Step 4: one neighbourhood of `0` on which all the local facts hold.
  have hev : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
      (∀ w, ν ∈ W w) ∧ AnalyticAt ℂ C ν ∧
      ((∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
        C ν = (∏ q ∈ Pos, Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹) ∧
      ∀ q ∈ Pos, AnalyticAt ℂ (cf q) (z q ν) ∧ AnalyticAt ℂ (df q) (z q ν) ∧
        (AnalyticAt ℂ (Λ q.1 q.2) (z q ν) → cf q (z q ν) = (Λ q.1 q.2 (z q ν))⁻¹) ∧
        (AnalyticAt ℂ (Λ q.1 q.2) (1 + z q ν) →
          Λ q.1 q.2 (1 + z q ν) ≠ 0 ∧ df q (z q ν) = (Λ q.1 q.2 (1 + z q ν))⁻¹) ∧
        (z q ν ≠ 0 → AnalyticAt ℂ (Λ q.1 q.2) (z q ν) ∧ Λ q.1 q.2 (z q ν) ≠ 0 ∧
          AnalyticAt ℂ (Λ q.1 q.2) (1 + z q ν)) := by
    have hWall : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ∀ w, ν ∈ W w := eventually_all.mpr hW
    have hq : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ∀ q ∈ Pos,
        AnalyticAt ℂ (cf q) (z q ν) ∧ AnalyticAt ℂ (df q) (z q ν) ∧
        (AnalyticAt ℂ (Λ q.1 q.2) (z q ν) → cf q (z q ν) = (Λ q.1 q.2 (z q ν))⁻¹) ∧
        (AnalyticAt ℂ (Λ q.1 q.2) (1 + z q ν) →
          Λ q.1 q.2 (1 + z q ν) ≠ 0 ∧ df q (z q ν) = (Λ q.1 q.2 (1 + z q ν))⁻¹) ∧
        (z q ν ≠ 0 → AnalyticAt ℂ (Λ q.1 q.2) (z q ν) ∧ Λ q.1 q.2 (z q ν) ≠ 0 ∧
          AnalyticAt ℂ (Λ q.1 q.2) (1 + z q ν)) := by
      refine (eventually_all_finset Pos).mpr fun q hqP => ?_
      have hq' : q.1 < q.2 := (Finset.mem_filter.mp hqP).2
      obtain ⟨hcA, hdA, hE⟩ := hcd q hq'
      filter_upwards [(hzt q).eventually hcA.eventually_analyticAt,
        (hzt q).eventually hdA.eventually_analyticAt, (hzt q).eventually hE] with ν h1 h2 h3
      exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2⟩
    filter_upwards [hWall, hC.eventually_analyticAt, hCν, hq] with ν h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set B := ball (0 : Fin r → ℂ) ρ with hB
  refine ⟨B, ball_mem_nhds 0 hρ, fun g => ?_⟩
  -- Step 5: the holomorphic function `H` for the point `g`.
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  set Ghat : Equiv.Perm (Fin r) → (Fin r → ℂ) → ℂ := fun w ν =>
    (∏ q ∈ Pos \ Inv w, cf q (z q ν)) * ∏ q ∈ Inv w, df q (z q ν) with hGhat
  set H : (Fin r → ℂ) → ℂ := fun ν =>
    ∑ w : Equiv.Perm (Fin r), borelHeightCharacter (fun i => ν (w⁻¹ i)) t *
      (Ghat w ν * h w g ν) with hHdef
  have hheight : ∀ w : Equiv.Perm (Fin r),
      Differentiable ℂ (fun ν : Fin r → ℂ => borelHeightCharacter (fun i => ν (w⁻¹ i)) t) :=
    fun w => (differentiable_borelHeightCharacter t).comp
      (differentiable_pi.2 fun i => differentiable_apply (w⁻¹ i))
  have hGhatA : ∀ w, ∀ ν ∈ B, AnalyticAt ℂ (Ghat w) ν := by
    intro w ν hν
    have hq := (hball ν hν).2.2.2
    refine (Finset.analyticAt_fun_prod _ fun q hq' => ?_).mul
      (Finset.analyticAt_fun_prod _ fun q hq' => ?_)
    · exact (hq q (Finset.mem_sdiff.mp hq').1).1.comp (hzA q ν)
    · exact (hq q (hInvPos w hq')).2.1.comp (hzA q ν)
  have hBW : ∀ w, B ⊆ W w := fun w ν hν => (hball ν hν).1 w
  have hHd : DifferentiableOn ℂ H B := by
    refine DifferentiableOn.fun_sum fun w _ => ?_
    refine (hheight w).differentiableOn.mul (DifferentiableOn.mul ?_ ((hhd w g).mono (hBW w)))
    exact fun ν hν => (hGhatA w ν hν).differentiableAt.differentiableWithinAt
  refine ⟨H, hHd, fun ψ V hψ hagree ν hν => ?_⟩
  -- Step 6: `ψ` is the sum of the continued Weyl terms on the common domain.
  set Ustar : Set (Fin r → ℂ) := ⋂ w, (U w ∪ Dc) with hUstar
  have hUo : IsOpen Ustar :=
    isOpen_iInter_of_finite fun w => ((hMmer w g).1).union (isOpen_kpEisensteinConvergenceSet l)
  have hUd : Dense Ustar :=
    dense_iInter_of_isOpen (fun w => ((hMmer w g).1).union (isOpen_kpEisensteinConvergenceSet l))
      (fun w => ((hMmer w g).2.1).mono subset_union_left)
  set term : Equiv.Perm (Fin r) → (Fin r → ℂ) → ℂ := fun w ν =>
    borelHeightCharacter (fun i => ν (w⁻¹ i)) t * G w ν g with hterm
  have htermMer : ∀ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))),
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (term w) Ustar := by
    intro w _
    have h1 := (isMeromorphicOn_univ_of_differentiable (hheight w)).mul
      ((hGmer w g).restrict_domain hUo hUd (iInter_subset (fun w => U w ∪ Dc) w))
    rw [univ_inter] at h1
    exact h1
  have hΦ : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (∑ w ∈ Finset.univ, term w) Ustar :=
    IsMeromorphicOn.sum Finset.univ hUo hUd htermMer
  have hψΦ : ∀ s ∈ V, s ∈ Ustar → ψ s = (∑ w ∈ Finset.univ, term w) s := by
    refine hψ.eq_of_eqOn_isOpen hΦ (isOpen_kpEisensteinConvergenceSet l)
      ((exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l 0).imp fun _ h => h.1) ?_
    intro s hs hsV _
    rw [hagree s hsV hs, Finset.sum_apply]
    have hexp := (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ
      hμ hω hl hf hF hs g).2
    refine hexp.trans (Finset.sum_congr rfl fun w _ => ?_)
    exact hGrel w s hs F hF g t ht
  -- Step 7: at the points of `B ∩ V` in the common domain with pairwise distinct coordinates,
  -- `C ψ = H` by the normalization of each Weyl term.
  set Dist : Set (Fin r → ℂ) := {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → ν i ≠ ν j} with hDist
  have hgood : EqOn (fun s => C s * ψ s) H (B ∩ V ∩ (Ustar ∩ Dist)) := by
    rintro s ⟨⟨hsB, hsV⟩, hsU, hsD⟩
    obtain ⟨hsW, -, hsC, hsq⟩ := hball s hsB
    have hzne : ∀ q ∈ Pos, z q s ≠ 0 := by
      intro q hq
      have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)) (sub_ne_zero.mpr (hsD _ _ hq'))
    have hgoodq : ∀ q ∈ Pos, AnalyticAt ℂ (Λ q.1 q.2) (z q s) ∧ Λ q.1 q.2 (z q s) ≠ 0 ∧
        AnalyticAt ℂ (Λ q.1 q.2) (1 + z q s) := fun q hq => (hsq q hq).2.2.2.2 (hzne q hq)
    have hCs : C s = (∏ q ∈ Pos, Λ q.1 q.2 (z q s))⁻¹ := by
      refine hsC fun i j hij => ?_
      exact (hgoodq (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)).1
    have hψs : ψ s = ∑ w, term w s := by
      rw [hψΦ s hsV hsU, Finset.sum_apply]
    have hnorm : ∀ w, C s * G w s g = Ghat w s * h w g s := by
      intro w
      have hrel := hhrel w g s ⟨hsW w, mem_iInter.mp hsU w⟩ fun q hq =>
        ⟨(hgoodq q (hInvPos w hq)).1, (hgoodq q (hInvPos w hq)).2.2⟩
      rw [hCs]
      exact inv_prod_mul_eq_of_mul_eq (hInvPos w) (fun q hq => (hgoodq q hq).2.1)
        (fun q hq => ((hsq q (hInvPos w hq)).2.2.2.1 (hgoodq q (hInvPos w hq)).2.2).1)
        (fun q hq => (hsq q hq).2.2.1 (hgoodq q hq).1)
        (fun q hq => ((hsq q (hInvPos w hq)).2.2.2.1 (hgoodq q (hInvPos w hq)).2.2).2) hrel
    show C s * ψ s = H s
    rw [hψs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hterm]
    rw [← hnorm w]
    ring
  -- Step 8: both sides are continuous on `B ∩ V`, and the good points are dense there.
  have hCcont : ContinuousOn C B := fun s hs =>
    (hball s hs).2.1.continuousAt.continuousWithinAt
  have hψcont : ContinuousOn ψ V :=
    (isHolomorphicOn_iff_differentiableOn_scalar.mp hψ.2.2.1).continuousOn
  have hDense : Dense (Ustar ∩ Dist) :=
    hUd.inter_of_isOpen_left (dense_setOf_pairwise_ne r) hUo
  have hsub : B ∩ V ⊆ closure (B ∩ V ∩ (Ustar ∩ Dist)) :=
    hDense.open_subset_closure_inter (isOpen_ball.inter hψ.1)
  exact hgood.of_subset_closure ((hCcont.mono inter_subset_left).mul
      (hψcont.mono inter_subset_right)) (hHd.continuousOn.mono inter_subset_left)
    inter_subset_left hsub ⟨hν.1, hν.2⟩

end Properties

/-! ### The Hilbert-symbol cover -/

/-- The flat constant-term holomorphy at the exceptional points follows from the holomorphy of the
L-normalized intertwining integrals near the closed positive chamber and from Bernstein–Lapid,
Theorem 2.3, for the Kazhdan–Patterson cover: `KPNormalizedIntertwiningHolomorphyStatement` and
`KPCoverSmoothSectionsStatement` imply `KPExceptionalFlatConstantTermHolomorphyStatement`, at the
same universe. -/
def KPExceptionalFlatConstantTermHolomorphyReductionStatement : Prop :=
  KPNormalizedIntertwiningHolomorphyStatement.{u} → KPCoverSmoothSectionsStatement.{u} →
    KPExceptionalFlatConstantTermHolomorphyStatement.{u}

/-- **The reduction.** Choose a Haar measure on `𝔸_K` of covolume one. For every permutation `w`,
the intertwining-integral clause `KPCoverSmoothIntertwiningMeromorphicContinuation` of
`KPCoverSmoothSectionsStatement`, applied to the Weyl conjugate `kpEisensteinWeylCharacter w ω`,
gives the continuations of `kpExceptionalFlatConstantTermHolomorphyProperties_of_normalizedIntertwining`.
-/
theorem kpExceptionalFlatConstantTermHolomorphyReduction :
    KPExceptionalFlatConstantTermHolomorphyReductionStatement.{u} := by
  intro hNorm hBL K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  obtain ⟨μ, hμ⟩ : ∃ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ :=
    ⟨adeleCovolumeHaar K, isCovolumeOneAdeleHaar_adeleCovolumeHaar K⟩
  refine kpExceptionalFlatConstantTermHolomorphyProperties_of_normalizedIntertwining _ c hOpen hπ
    _ _ _ ε μ hμ (hNorm K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) ?_
  intro ω l hω hl w f hf
  obtain ⟨-, hI, -, -⟩ := hBL K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ
  obtain ⟨Mw, U, hMw⟩ := hI ω l hω hl w _
    ((isConjugateCharacter_iff_kpEisensteinWeylCharacter _ c _
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff
        hTor) w ω _).mpr rfl)
  obtain ⟨hmer, -, hcont⟩ := hMw f hf
  exact ⟨Mw f, U, hmer, hcont⟩

end Langlands.KazhdanPatterson
