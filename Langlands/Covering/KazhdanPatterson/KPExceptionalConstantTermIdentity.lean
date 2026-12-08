import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwiningLimit
import Langlands.Global.Factors.HeckeCompletedLFunctionNormPole
import Langlands.Covering.KazhdanPatterson.KPExceptionalBorelConstantTermLimit
import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationFromConstantTerm
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement
import Langlands.Covering.AdeleCovolumeDomain
import Langlands.Analysis.SeveralComplex.ParametricHolomorphy

/-!
# The Borel constant term of the exceptional residue

At an exceptional quasicharacter `ω` of Kazhdan and Patterson (*Metaplectic forms*, §II.1,
p. 114), the constant term along the Borel subgroup of the residue `θ(·, f)` of the Eisenstein
series is the normalized long intertwining operator `Ĩ_{w₀} f`. This module derives that identity
from three Library propositions about the continued Eisenstein series and intertwining integrals:
the uniform holomorphy of the normalized series (`KPEisensteinUniformHolomorphyProperties`), the
continued constant term formula (`KPContinuedConstantTermProperties`) and the holomorphy of the
L-normalized intertwining integrals (`KPNormalizedIntertwiningHolomorphyProperties`).

The cover-level result is the proposition `KPExceptionalConstantTermIdentity`, proved by
`kpExceptionalConstantTermIdentity`. The analytic inputs are
`tendstoLocallyUniformly_of_locallyUniformHolomorphic` (a family holomorphic in `ν` and locally
bounded converges locally uniformly as `ν → ν₀`), `tendsto_inv_prod_mul_of_eventually_eq_mul`
(the limit of a quotient given by a cross-multiplied identity) and
`isCovolumeOneAdeleHaar_unique` (the covolume-one Haar measure on `𝔸_K` is unique).
-/

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic Metric
open Langlands.Analysis.SeveralComplex (norm_fderiv_le_of_forall_norm_le)
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Haar

/-- Two additive Haar measures on `𝔸_K` for which `𝔸_K / K` has volume one are equal. -/
theorem isCovolumeOneAdeleHaar_unique {K : Type u} [Field K] [NumberField K]
    {μ μ' : @Measure (Adeles K) (borel (Adeles K))} (hμ : IsCovolumeOneAdeleHaar μ)
    (hμ' : IsCovolumeOneAdeleHaar μ') : μ = μ' := by
  let : MeasurableSpace (Adeles K) := borel _
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have := hμ.1
  have := hμ'.1
  have h := Measure.isAddLeftInvariant_eq_smul μ μ'
  have h1 := congrArg (fun m : Measure (Adeles K) => m (adeleCovolumeDomain K)) h
  simp only [Measure.smul_apply, measure_adeleCovolumeDomain K hμ,
    measure_adeleCovolumeDomain K hμ', ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  have hc : Measure.addHaarScalarFactor μ μ' = 1 := by exact_mod_cast h1.symm
  rw [h, hc, one_smul]

end Haar

section Analysis

variable {r : ℕ}

/-- Let `H ν g` be holomorphic in `ν` on a neighbourhood `W` of `ν₀` for every `g` in a weakly
locally compact space, and bounded on `W × C` for every compact `C`. If `Φ ν = H ν` eventually along
a filter `L ≤ 𝓝 ν₀`, then `Φ ν → H ν₀` locally uniformly along `L`. The Cauchy estimate bounds the
derivative in `ν` uniformly on compact sets, which gives a Lipschitz bound near `ν₀`. -/
theorem tendstoLocallyUniformly_of_locallyUniformHolomorphic {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] {H Φ : (Fin r → ℂ) → X → ℂ} {W : Set (Fin r → ℂ)}
    {ν₀ : Fin r → ℂ} (hW : W ∈ 𝓝 ν₀) (hH : ∀ g, DifferentiableOn ℂ (fun ν => H ν g) W)
    (hbd : ∀ C : Set X, IsCompact C → ∃ M : ℝ, ∀ ν ∈ W, ∀ g ∈ C, ‖H ν g‖ ≤ M)
    {L : Filter (Fin r → ℂ)} (hL : L ≤ 𝓝 ν₀) (hΦ : ∀ᶠ ν in L, Φ ν = H ν) :
    TendstoLocallyUniformly Φ (H ν₀) L := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε g₀
  obtain ⟨C, hCc, hCn⟩ := exists_compact_mem_nhds g₀
  obtain ⟨M, hM⟩ := hbd C hCc
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.mp hW
  have hlip : ∀ g ∈ C, ∀ ν ∈ ball ν₀ (ρ / 2),
      ‖H ν g - H ν₀ g‖ ≤ (M / (ρ / 4)) * ‖ν - ν₀‖ := by
    intro g hg ν hν
    have hderiv : ∀ y ∈ ball ν₀ (ρ / 2), ‖fderiv ℂ (fun ν => H ν g) y‖ ≤ M / (ρ / 4) := by
      intro y hy
      have hsub : ball y (ρ / 2) ⊆ W := by
        intro z hz
        apply hρW
        rw [mem_ball] at hy hz ⊢
        calc dist z ν₀ ≤ dist z y + dist y ν₀ := dist_triangle _ _ _
          _ < ρ / 2 + ρ / 2 := add_lt_add hz hy
          _ = ρ := by ring
      exact norm_fderiv_le_of_forall_norm_le (by positivity) (by linarith) ((hH g).mono hsub)
        (fun z hz => hM z (hsub hz) g hg)
    have hdiff : ∀ y ∈ ball ν₀ (ρ / 2), DifferentiableAt ℂ (fun ν => H ν g) y := by
      intro y hy
      exact ((hH g).mono ((ball_subset_ball (by linarith)).trans hρW)).differentiableAt
        (isOpen_ball.mem_nhds hy)
    have := (convex_ball ν₀ (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hderiv
      (mem_ball_self (by positivity)) hν
    simpa using this
  have hball : ∀ᶠ ν in 𝓝 ν₀, ν ∈ ball ν₀ (ρ / 2) ∧ (M / (ρ / 4)) * ‖ν - ν₀‖ < ε := by
    have h1 : ∀ᶠ ν in 𝓝 ν₀, ν ∈ ball ν₀ (ρ / 2) :=
      isOpen_ball.mem_nhds (mem_ball_self (by positivity))
    have hcont : Continuous fun ν : Fin r → ℂ => (M / (ρ / 4)) * ‖ν - ν₀‖ := by fun_prop
    have h2 : ∀ᶠ ν in 𝓝 ν₀, (M / (ρ / 4)) * ‖ν - ν₀‖ < ε := by
      have := hcont.tendsto ν₀
      simp only [sub_self, norm_zero, mul_zero] at this
      exact this.eventually (gt_mem_nhds hε)
    exact h1.and h2
  refine ⟨C, hCn, ?_⟩
  filter_upwards [hΦ, hL hball] with ν hν hν' g hg
  rw [hν, dist_comm, dist_eq_norm]
  exact (hlip g hg ν hν'.1).trans_lt hν'.2

/-- Let `N` be a finite set of indices. Suppose that eventually along `L` the values `Λ q ν` and
`Λ₁ q ν` (`q ∈ N`) are nonzero, `c q ν = (Λ₁ q ν)⁻¹`, and
`(∏_{q ∈ N} Λ₁ q ν) I(ν) = (∏_{q ∈ N} Λ q ν) h(ν)`. If `c q → a q` and `h → b` along `L`, then
`(∏_{q ∈ N} Λ q ν)⁻¹ I(ν) → (∏_{q ∈ N} a q) b`. -/
theorem tendsto_inv_prod_mul_of_eventually_eq_mul {ι : Type*} {N : Finset ι}
    {Λ Λ₁ c : ι → (Fin r → ℂ) → ℂ} {I h : (Fin r → ℂ) → ℂ} {a : ι → ℂ} {b : ℂ}
    {L : Filter (Fin r → ℂ)} (hc : ∀ q ∈ N, Tendsto (c q) L (𝓝 (a q)))
    (hh : Tendsto h L (𝓝 b))
    (hev : ∀ᶠ ν in L, (∀ q ∈ N, Λ q ν ≠ 0 ∧ Λ₁ q ν ≠ 0 ∧ c q ν = (Λ₁ q ν)⁻¹) ∧
      (∏ q ∈ N, Λ₁ q ν) * I ν = (∏ q ∈ N, Λ q ν) * h ν) :
    Tendsto (fun ν => (∏ q ∈ N, Λ q ν)⁻¹ * I ν) L (𝓝 ((∏ q ∈ N, a q) * b)) := by
  have hprod : Tendsto (fun ν => (∏ q ∈ N, c q ν) * h ν) L (𝓝 ((∏ q ∈ N, a q) * b)) :=
    (tendsto_finsetProd _ fun q hq => hc q hq).mul hh
  refine hprod.congr' ?_
  filter_upwards [hev] with ν hν
  obtain ⟨hq, hid⟩ := hν
  have hA : (∏ q ∈ N, Λ₁ q ν) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hqN => (hq q hqN).2.1
  have hB : (∏ q ∈ N, Λ q ν) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hqN => (hq q hqN).1
  have hcprod : ∏ q ∈ N, c q ν = (∏ q ∈ N, Λ₁ q ν)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun q hqN => (hq q hqN).2.2
  rw [hcprod]
  symm
  rw [inv_mul_eq_iff_eq_mul₀ hB, mul_left_comm, ← hid, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]

/-- If for every pair `i < j` a property `P i j s` holds for `s` near `b`, then near `0` it holds
at `s = b + n(ν i - ν j)` for all pairs `i < j` at once. -/
theorem eventually_forall_lt_affine (n : ℕ) (b : ℂ) {P : Fin r → Fin r → ℂ → Prop}
    (h : ∀ i j : Fin r, i < j → ∀ᶠ s in 𝓝 b, P i j s) :
    ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ∀ i j : Fin r, i < j → P i j (b + n * (ν i - ν j)) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i < j
  · have hc : Tendsto (fun ν : Fin r → ℂ => b + (n : ℂ) * (ν i - ν j)) (𝓝 0) (𝓝 b) := by
      have : Continuous (fun ν : Fin r → ℂ => b + (n : ℂ) * (ν i - ν j)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually (h i j hij)] with ν hν _ using hν
  · exact Eventually.of_forall fun ν h => absurd h hij

end Analysis

section Cover

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The Borel constant term of the exceptional residue, for the cover given by `D` with the lift
`σ` of the rational points and the measure `μ` on `𝔸_K`. Assume the uniform holomorphy of the
continued Eisenstein series (`KPEisensteinUniformHolomorphyProperties`), the continued constant
term formula (`KPContinuedConstantTermProperties`), the holomorphy of the L-normalized
intertwining integrals (`KPNormalizedIntertwiningHolomorphyProperties`), and that `μ` is an
additive Haar measure with `meas(𝔸_K / K) = 1`. Let `ω`, `l`, `χ`, `Λ`, `Eis`, `Iw` and `U` satisfy
the hypotheses of `KPExceptionalGlobalKernelProperties`. Then for every residue `θ` of `Eis`, every
residue `Ĩ` of `Iw` (both as in `IsKPExceptionalResidue`) and every `f ∈ 𝓕₀(ω)`, the constant
term of `θ f` along the Borel subgroup is `Ĩ f`. -/
def KPExceptionalConstantTermIdentity : Prop :=
  KPEisensteinUniformHolomorphyProperties D c hOpen hπ hA σ hσ ε →
  KPContinuedConstantTermProperties D c hOpen hπ hA σ hσ ε →
  KPNormalizedIntertwiningHolomorphyProperties D c hOpen hπ hA σ hσ ε →
  IsCovolumeOneAdeleHaar μ →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis Iw : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν) ∧
            ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
              IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
              letI := D.adelicTopology
              borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                  Fin.revPerm (F ν) g =
                borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U ∧
          IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) U) →
      ∀ θ Ĩ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
        IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Iw U Ĩ →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          letI := D.adelicTopology
          borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f) = Ĩ f

theorem kpExceptionalConstantTermIdentity :
    KPExceptionalConstantTermIdentity D c hOpen hπ hA σ hσ ε μ := by
  intro huni hcont hNIH hμ ω l hEisC hl hω χ hχ Λ hΛ Eis Iw U hdom hmer θ Ĩ hθ hĨ f hf
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
  have hWLC : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  obtain ⟨Lb, hLc, hLb, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  have hdomE : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν) :=
    fun ν hν f hf F hF => (hdom ν hν f hf F hF).1
  have hmerE : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U :=
    fun f hf g => (hmer f hf g).1
  obtain ⟨ha, -, -, -, he⟩ := huni ω l hEisC hl χ hχ Λ hΛ Eis U hdomE hmerE f hf
  obtain ⟨W₀, hW₀, H, hHd, hHb, heqH⟩ := he hω θ hθ
  obtain ⟨μ', hμ', Mw, DM, hMw, hMwI, -, hCT⟩ := hcont ω l hEisC hl Eis U hdomE hmerE f hf
  obtain rfl : μ = μ' := isCovolumeOneAdeleHaar_unique hμ hμ'
  show borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f) = Ĩ f
  funext g
  -- An Iwasawa diagonal of `g`, the one used by `flatBorelFamily`.
  obtain ⟨t₀, ht₀, hflat⟩ : ∃ t₀ : Fin r → Ideles K,
      IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t₀ ∧
      ∀ (φ : D.cocycle.Extension → ℂ) (ν : Fin r → ℂ),
        flatBorelFamily (kpNumberFieldAdelicProjection D) φ ν g =
          borelHeightCharacter ν t₀ * φ g :=
    ⟨_, (exists_isBorelIwasawaDiagonal _).choose_spec, fun φ ν => rfl⟩
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  have hUo : IsOpen U := (hmer f hf g).1.1
  have hUd : Dense U := (hmer f hf g).1.2.1
  have hDMo : IsOpen DM := (hMw 1 g).1
  have hDMd : Dense DM := (hMw 1 g).2.1
  -- Analytic reciprocals of the `Λ i j` near `0` and near `1`.
  have hrec0 : ∀ i j : Fin r, i < j → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ s in 𝓝 0, AnalyticAt ℂ (Λ i j) s → g s = (Λ i j s)⁻¹ :=
    fun i j hij => hω.exists_analyticAt_inv_completedLFunction hl hij (hχ i j hij) (hΛ i j hij)
  choose! g₀ hg₀ hg₀Λ using hrec0
  have hrec1 : ∀ i j : Fin r, i < j → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ s in 𝓝 1, AnalyticAt ℂ (Λ i j) s → g s = (Λ i j s)⁻¹ := by
    intro i j hij
    have hβ := HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles
      (hω.norm_rootCharacter hl hij (hχ i j hij))
    refine (hΛ i j hij).exists_analyticAt_inv_eq hβ ?_
    have hji : (i.val : ℝ) < j.val := by exact_mod_cast hij
    simp only [Complex.one_re]
    linarith
  choose! c₁ hc₁ hc₁Λ using hrec1
  have hloc : ∀ (a : ℂ) (gg : Fin r → Fin r → ℂ → ℂ),
      (∀ i j : Fin r, i < j → AnalyticAt ℂ (gg i j) a ∧
        ∀ᶠ s in 𝓝 a, AnalyticAt ℂ (Λ i j) s → gg i j s = (Λ i j s)⁻¹) →
      ∀ i j : Fin r, i < j → ∀ᶠ s in 𝓝 a,
        AnalyticAt ℂ (Λ i j) s → Λ i j s ≠ 0 ∧ gg i j s = (Λ i j s)⁻¹ := by
    intro a gg hgg i j hij
    filter_upwards [eventually_ne_zero_of_eq_inv ((hΛ i j hij).1 a (Set.mem_univ a))
      ((hΛ i j hij).not_eventually_eq_zero a) (hgg i j hij).1.continuousAt (hgg i j hij).2,
      (hgg i j hij).2] with s hs1 hs2 han
    exact ⟨hs1 han, hs2 han⟩
  have hev0 : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ∀ i j : Fin r, i < j →
      AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) →
        Λ i j (n * (ν i - ν j)) ≠ 0 ∧
          g₀ i j (n * (ν i - ν j)) = (Λ i j (n * (ν i - ν j)))⁻¹ := by
    have h := eventually_forall_lt_affine n 0
      (P := fun i j s => AnalyticAt ℂ (Λ i j) s → Λ i j s ≠ 0 ∧ g₀ i j s = (Λ i j s)⁻¹)
      (hloc 0 g₀ fun i j hij => ⟨hg₀ i j hij, hg₀Λ i j hij⟩)
    simpa only [zero_add] using h
  have hev1 : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ∀ i j : Fin r, i < j →
      AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j)) →
        Λ i j (1 + n * (ν i - ν j)) ≠ 0 ∧
          c₁ i j (1 + n * (ν i - ν j)) = (Λ i j (1 + n * (ν i - ν j)))⁻¹ :=
    eventually_forall_lt_affine n 1
      (P := fun i j s => AnalyticAt ℂ (Λ i j) s → Λ i j s ≠ 0 ∧ c₁ i j s = (Λ i j s)⁻¹)
      (hloc 1 c₁ fun i j hij => ⟨hc₁ i j hij, hc₁Λ i j hij⟩)
  -- The filter: `ν → 0` through `U ∩ DM` where all the `Λ i j` are analytic at `n(νᵢ - νⱼ)`
  -- and at `1 + n(νᵢ - νⱼ)`.
  set U' : Set (Fin r → ℂ) := U ∩ DM ∩
    {ν | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))} with hU'
  set T : Set (Fin r → ℂ) :=
    {ν | ν ∈ U' ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} with hT
  have hU'd : Dense U' := (hUd.inter_of_isOpen_left hDMd hUo).inter_of_isOpen_left
    (dense_setOf_forall_analyticAt_affine n 1 hΛm) (hUo.inter hDMo)
  have hLne : (𝓝[T] (0 : Fin r → ℂ)).NeBot :=
    neBot_nhdsWithin_kpExceptionalResidueDomain n hΛm hU'd
  have hLDom : 𝓝[T] (0 : Fin r → ℂ) ≤ 𝓝[{ν | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0 :=
    nhdsWithin_mono _ fun ν hν => ⟨hν.1.1.1, hν.2⟩
  have hnzT : ∀ᶠ ν in 𝓝[T] (0 : Fin r → ℂ),
      ∀ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
        Λ q.1 q.2 (n * (ν q.1 - ν q.2)) ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hev0] with ν hνT h0 q hq
    have hlt := (Finset.mem_filter.mp hq).2
    exact (h0 q.1 q.2 hlt (hνT.2 q.1 q.2 hlt)).1
  -- The normalized Eisenstein series converges locally uniformly to `H 0 = θ f`.
  have hΦ : ∀ᶠ ν in 𝓝[T] (0 : Fin r → ℂ),
      (fun x => (∏ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
        Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹ * Eis ν f x) = H ν := by
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hW₀] with ν hνT hνW
    funext x
    exact heqH ν ⟨hνW, hνT.1.1.1, hνT.2⟩ x
  have hlimH : TendstoLocallyUniformly
      (fun ν x => (∏ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
        Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹ * Eis ν f x) (H 0) (𝓝[T] 0) :=
    tendstoLocallyUniformly_of_locallyUniformHolomorphic hW₀ hHd hHb nhdsWithin_le_nhds hΦ
  have hlimU := tendstoLocallyUniformlyOn_univ.mpr hlimH
  have hθH : θ f = H 0 := by
    funext x
    exact tendsto_nhds_unique ((hθ f hf x).mono_left hLDom) (hlimU.tendsto_at (Set.mem_univ x))
  have hEisT : ∀ᶠ ν in 𝓝[T] (0 : Fin r → ℂ), Continuous (Eis ν f) ∧
      ∀ (a : upperUnipotent r K) (x : D.cocycle.Extension),
        Eis ν f (Lb (rationalUpperUnipotent a) * x) = Eis ν f x := by
    filter_upwards [eventually_mem_nhdsWithin] with ν hνT
    refine ⟨(ha ν hνT.1.1.1).1, fun a x => ?_⟩
    rw [hLrat]
    exact (ha ν hνT.1.1.1).2 a.val x
  have hH0c : Continuous (H 0) :=
    hlimH.continuous (hEisT.mono fun ν hν => continuous_const.mul hν.1).frequently
  have hH0rat : ∀ (a : upperUnipotent r K) (x : D.cocycle.Extension),
      H 0 (Lb (rationalUpperUnipotent a) * x) = H 0 x := by
    intro a x
    refine tendsto_nhds_unique (hlimU.tendsto_at (Set.mem_univ _))
      ((hlimU.tendsto_at (Set.mem_univ x)).congr' ?_)
    filter_upwards [hEisT] with ν hν
    rw [hν.2 a x]
  -- The per-root limits of the reciprocals; they vanish at the simple roots.
  have hΛlim : ∀ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
      Tendsto (fun ν : Fin r → ℂ => (Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹) (𝓝[T] 0)
        (𝓝 (g₀ q.1 q.2 0)) := by
    intro q hq
    have hlt := (Finset.mem_filter.mp hq).2
    have hz : Tendsto (fun ν : Fin r → ℂ => (n : ℂ) * (ν q.1 - ν q.2)) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun ν : Fin r → ℂ => (n : ℂ) * (ν q.1 - ν q.2)) := by fun_prop
      simpa using this.tendsto 0
    have hcont : Tendsto (fun ν : Fin r → ℂ => g₀ q.1 q.2 (n * (ν q.1 - ν q.2))) (𝓝 0)
        (𝓝 (g₀ q.1 q.2 0)) :=
      (hg₀ q.1 q.2 hlt).continuousAt.tendsto.comp hz
    refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hev0] with ν hνT h0
    exact (h0 q.1 q.2 hlt (hνT.2 q.1 q.2 hlt)).2
  have hα0 : ∀ q : Fin r × Fin r, q.2.val = q.1.val + 1 → g₀ q.1 q.2 0 = 0 := by
    intro q hq
    have hlt : q.1 < q.2 := by rw [Fin.lt_def]; omega
    exact (hΛ q.1 q.2 hlt).eq_zero_of_eq_inv_of_eq_norm (hω.rootCharacter_eq hq (hχ q.1 q.2 hlt))
      (hg₀ q.1 q.2 hlt).continuousAt (hg₀Λ q.1 q.2 hlt)
  -- The point `0` lies in the closed positive chamber.
  have hcham : ∀ i j : Fin r, i < j →
      l j + ((0 : Fin r → ℂ) j).re ≤ l i + ((0 : Fin r → ℂ) i).re := by
    intro i j hij
    have h := hω.natCast_mul_sub_eq hl hij.le
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hji : (i.val : ℝ) < j.val := by exact_mod_cast hij
    simp only [Pi.zero_apply, Complex.zero_re, add_zero]
    by_contra hlt
    push Not at hlt
    have := mul_neg_of_pos_of_neg hn (by linarith : l i - l j < 0)
    linarith
  -- Each Weyl term, normalized by the factors of its inversions, has a limit.
  have hlimw : ∀ w : Equiv.Perm (Fin r), ∃ b : ℂ, Tendsto (fun ν : Fin r → ℂ =>
      (∏ q ∈ permutationInversions r w⁻¹, Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹ *
        flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw w⁻¹ ν) (fun i => ν (w⁻¹⁻¹ i)) g)
      (𝓝[T] 0) (𝓝 b) := by
    intro w
    obtain ⟨W, hW, hWh⟩ := hNIH μ hμ ω l hEisC hl χ hχ Λ hΛ w⁻¹ f hf (Mw w⁻¹) DM (hMw w⁻¹)
      (fun ν hν F hF g t ht => hMwI ν hν F hF w⁻¹ g t ht) 0 hcham
    obtain ⟨h, hh, hid⟩ := hWh g
    have hsub : ∀ q ∈ permutationInversions r w⁻¹, q.1 < q.2 :=
      fun q hq => ((mem_permutationInversions_iff r w⁻¹ q).mp hq).1
    have hc : ∀ q ∈ permutationInversions r w⁻¹,
        Tendsto (fun ν : Fin r → ℂ => c₁ q.1 q.2 (1 + n * (ν q.1 - ν q.2))) (𝓝[T] 0)
          (𝓝 (c₁ q.1 q.2 1)) := by
      intro q hq
      have hz : Tendsto (fun ν : Fin r → ℂ => 1 + (n : ℂ) * (ν q.1 - ν q.2)) (𝓝 0) (𝓝 1) := by
        have : Continuous (fun ν : Fin r → ℂ => 1 + (n : ℂ) * (ν q.1 - ν q.2)) := by fun_prop
        simpa using this.tendsto 0
      exact ((hc₁ q.1 q.2 (hsub q hq)).continuousAt.tendsto.comp hz).mono_left
        nhdsWithin_le_nhds
    have hh0 : Tendsto h (𝓝[T] 0) (𝓝 (h 0)) :=
      (hh.continuousOn.continuousAt hW).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ν in 𝓝[T] (0 : Fin r → ℂ),
        (∀ q ∈ permutationInversions r w⁻¹, Λ q.1 q.2 (n * (ν q.1 - ν q.2)) ≠ 0 ∧
          Λ q.1 q.2 (1 + n * (ν q.1 - ν q.2)) ≠ 0 ∧
          c₁ q.1 q.2 (1 + n * (ν q.1 - ν q.2)) = (Λ q.1 q.2 (1 + n * (ν q.1 - ν q.2)))⁻¹) ∧
        (∏ q ∈ permutationInversions r w⁻¹, Λ q.1 q.2 (1 + n * (ν q.1 - ν q.2))) *
            Mw w⁻¹ ν g =
          (∏ q ∈ permutationInversions r w⁻¹, Λ q.1 q.2 (n * (ν q.1 - ν q.2))) * h ν := by
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hev0,
        nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hW] with ν hνT h0 h1 hνW
      refine ⟨fun q hq => ?_, hid ν ⟨hνW, hνT.1.1.2⟩ fun q hq => ?_⟩
      · have hlt := hsub q hq
        exact ⟨(h0 q.1 q.2 hlt (hνT.2 q.1 q.2 hlt)).1, (h1 q.1 q.2 hlt (hνT.1.2 q.1 q.2 hlt)).1,
          (h1 q.1 q.2 hlt (hνT.1.2 q.1 q.2 hlt)).2⟩
      · have hlt := (Finset.mem_filter.mp hq).2.1
        exact ⟨hνT.2 q.1 q.2 hlt, hνT.1.2 q.1 q.2 hlt⟩
    have hlim := tendsto_inv_prod_mul_of_eventually_eq_mul (N := permutationInversions r w⁻¹)
      (Λ := fun q ν => Λ q.1 q.2 (n * (ν q.1 - ν q.2)))
      (Λ₁ := fun q ν => Λ q.1 q.2 (1 + n * (ν q.1 - ν q.2)))
      (c := fun q ν => c₁ q.1 q.2 (1 + n * (ν q.1 - ν q.2)))
      (I := fun ν => Mw w⁻¹ ν g) hc hh0 hev
    have hheight : Continuous
        (fun ν : Fin r → ℂ => borelHeightCharacter (fun i => ν (w⁻¹⁻¹ i)) t₀) :=
      (differentiable_borelHeightCharacter t₀).continuous.comp
        (continuous_pi fun i => continuous_apply _)
    refine ⟨_, (((hheight.tendsto 0).mono_left nhdsWithin_le_nhds).mul hlim).congr' ?_⟩
    filter_upwards with ν
    rw [hflat]
    ring
  choose β hβ using hlimw
  -- The continuation of the long intertwining integral from the constant term formula is `Iw`.
  have hMI : ∀ ν ∈ DM ∩ U, Mw Fin.revPerm ν g = Iw ν f g := by
    let Wd : Set (Fin r → ℂ) := {ν | IsKPEisensteinDominant (fun i => l i + (ν i).re)}
    have hWdo : IsOpen Wd := by
      have heq : Wd = (borelZeroSumProjection r) ⁻¹' kpEisensteinZeroSumDominantChamber l := by
        ext z
        change IsKPEisensteinDominant (fun i => l i + (z i).re) ↔
          IsKPEisensteinDominant (fun i => l i + ((borelZeroSumProjection r z).val i).re)
        simp only [IsKPEisensteinDominant, borelZeroSumProjection_apply, Complex.sub_re]
        constructor <;> intro H i j hij <;> have h := H i j hij <;> linarith
      rw [heq]
      exact (kpEisensteinZeroSumDominantChamber_isOpen l).preimage
        (borelZeroSumProjection r).continuous
    have hWdne : Wd.Nonempty := by
      obtain ⟨z, hz⟩ := kpEisensteinZeroSumDominantChamber_nonempty l
      exact ⟨z.val, hz⟩
    have hrev : ∀ ν : Fin r → ℂ,
        (fun i => ν ((Fin.revPerm : Equiv.Perm (Fin r))⁻¹ i)) = fun i => ν (Fin.rev i) := by
      intro ν
      funext i
      simp [Equiv.Perm.inv_def, Fin.revPerm_symm]
    refine (hMw Fin.revPerm g).eqOn_of_eqOn_open (hmer f hf g).2 hWdo hWdne ?_
    intro ν hν
    have h1 := hMwI ν hν.1 (flatBorelFamily (kpNumberFieldAdelicProjection D) f)
      (isFlatBorelFamily_flatBorelFamily _ f) Fin.revPerm g t₀ ht₀
    have h2 := (hdom ν hν.1 f hf _ (isFlatBorelFamily_flatBorelFamily _ f)).2 g t₀ ht₀
    rw [hrev] at h1
    exact mul_left_cancel₀ (borelHeightCharacter_ne_zero _ t₀) (h1.symm.trans h2)
  have hinv : (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ = Fin.revPerm := by
    ext i
    simp [Equiv.Perm.inv_def, Fin.revPerm_symm]
  have hfac : ∀ᶠ ν in 𝓝[T] (0 : Fin r → ℂ), ∀ w : Equiv.Perm (Fin r),
      flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw w⁻¹ ν) (fun i => ν (w⁻¹⁻¹ i)) g =
        (∏ q ∈ permutationInversions r w⁻¹, Λ q.1 q.2 (n * (ν q.1 - ν q.2))) *
          ((∏ q ∈ permutationInversions r w⁻¹, Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹ *
            flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw w⁻¹ ν)
              (fun i => ν (w⁻¹⁻¹ i)) g) := by
    filter_upwards [hnzT] with ν hν w
    have hne : (∏ q ∈ permutationInversions r w⁻¹, Λ q.1 q.2 (n * (ν q.1 - ν q.2))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => hν q (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((mem_permutationInversions_iff r w⁻¹ q).mp hq).1⟩)
    exact (mul_inv_cancel_left₀ hne _).symm
  have hctT : ∀ᶠ ν in 𝓝[T] (0 : Fin r → ℂ),
      borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (Eis ν f) g =
        ∑ w : Equiv.Perm (Fin r), flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw w⁻¹ ν)
          (fun i => ν (w⁻¹⁻¹ i)) g := by
    filter_upwards [eventually_mem_nhdsWithin] with ν hνT
    rw [hCT ν ⟨hνT.1.1.1, hνT.1.1.2⟩ g]
    exact (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r))) (fun w =>
      flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw w ν) (fun i => ν (w⁻¹ i)) g)).symm
  have hlongT : ∀ᶠ ν in 𝓝[T] (0 : Fin r → ℂ),
      flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ ν)
          (fun i => ν ((Fin.revPerm : Equiv.Perm (Fin r))⁻¹⁻¹ i)) g =
        borelHeightCharacter (fun i => ν (Fin.rev i)) t₀ * Iw ν f g := by
    filter_upwards [eventually_mem_nhdsWithin] with ν hνT
    rw [hflat, inv_inv, hinv, hMI ν ⟨hνT.1.1.2, hνT.1.1.1⟩]
    rfl
  have key := kpExceptionalBorelConstantTermLimit
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) Lb μ hμ hLc hLb hLrat (𝓝[T] 0) hLne
    nhdsWithin_le_nhds (fun q ν => Λ q.1 q.2 (n * (ν q.1 - ν q.2))) (fun q => g₀ q.1 q.2 0)
    (fun ν => Eis ν f) (H 0) g t₀ (fun ν => Iw ν f g) (Ĩ f g)
    (fun w ν => flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw w⁻¹ ν)
      (fun i => ν (w⁻¹⁻¹ i)) g)
    (fun w ν => (∏ q ∈ permutationInversions r w⁻¹, Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹ *
      flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw w⁻¹ ν) (fun i => ν (w⁻¹⁻¹ i)) g) β
    hEisT hH0c hH0rat hlimH ((hĨ f hf g).mono_left hLDom) hΛlim hα0 hβ hnzT hfac hctT hlongT
  rw [hθH]
  exact key

end Cover

end Langlands.KazhdanPatterson
