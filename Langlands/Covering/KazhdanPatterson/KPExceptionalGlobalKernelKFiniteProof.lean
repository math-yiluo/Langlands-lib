import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPTranslatedWhittakerLimit
import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationKFinite
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteFromInputs
import Langlands.Covering.KazhdanPatterson.KPEisensteinLimitEquivarianceKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyKFiniteProof

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic Metric
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Cover

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] {r : ℕ} {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

-- Only the bounds for the given exceptional residue and automorphy on U are needed.
set_option maxHeartbeats 1500000 in
private theorem kernel_of_exceptional_bounds
    (huni : HasKPExceptionalUniformBounds D c hOpen hπ hA σ hσ ε)
    (hcont : KPContinuedConstantTermKFiniteProperties D c hOpen hπ hA σ hσ ε)
    (hNIH : KPNormalizedIntertwiningHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε)
    (hRes : KPExceptionalResidueKFiniteProperties D c hOpen hπ hA σ hσ ε)
    (hμ : IsCovolumeOneAdeleHaar μ) :
    KPExceptionalGlobalKernelKFiniteProperties D c hOpen hπ hA σ hσ ε μ := by
  intro ω l S hEisC hl hω χ hχ Λ hΛ Eis Iw U hdom hmer
  have hdomE : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν) :=
    fun ν hν f hf F hF => (hdom ν hν f hf F hF).1
  have hdomI : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
          IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
          letI := D.adelicTopology
          borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
              Fin.revPerm (F ν) g =
            borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g :=
    fun ν hν f hf F hF => (hdom ν hν f hf F hF).2
  have hmerE : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U :=
    fun f hf g => (hmer f hf g).1
  have hmerI : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) U :=
    fun f hf g => (hmer f hf g).2
  refine ⟨kpExceptionalLongIntertwiningLimitKFinite D c hOpen hπ hA σ hσ ε μ hNIH hμ ω l hEisC hl hω
    χ hχ Λ hΛ Iw U hdomI hmerI, ?_⟩
  intro θ Ĩ hθ hĨ f hf
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
  obtain ⟨Lb, hLc, hLb, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  have hct : ∀ f ∈ S,
      (letI := D.adelicTopology
       borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f)) = Ĩ f := by
    intro f hf
    have hWLC : WeaklyLocallyCompactSpace D.cocycle.Extension :=
      weaklyLocallyCompactSpace_of_isLocalHomeomorph
        (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
    obtain ⟨ha, -, -, he⟩ := huni ω l hEisC hl χ hχ Λ hΛ Eis U hdomE hmerE f hf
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
      have hWdo := isOpen_setOf_isKPEisensteinDominant l
      have hWdne := nonempty_setOf_isKPEisensteinDominant l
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
  refine ⟨hct f hf, ?_, ?_, ?_⟩
  · intro h htranslate
    have hR := ((hRes ω l hEisC hl hω χ hχ Λ hΛ Eis U hdomE hmerE).2 θ hθ f hf).2 h htranslate
    rw [← hct _ htranslate, hR, borelConstantTerm_rightTranslation, hct f hf]
  · intro hzero
    rw [← hct f hf, hzero, borelConstantTerm_zero]
  · intro hzero
    obtain ⟨W, hWo, h0W, d, hd, hdne, G, hGd, hGE, hGsm, -, -⟩ :=
      kpEisensteinLocalRegularizationKFinite K n r A D c hOpen hπ hA σ hσ ε ω l hEisC hl Eis U hdomE hmerE f hf 0
    obtain ⟨-, -, -, he⟩ := huni ω l hEisC hl χ hχ Λ hΛ Eis U hdomE hmerE f hf
    obtain ⟨e, N, b, hb⟩ := kpExceptionalResidueJetExpansion D c ω l hl hω χ hχ Λ hΛ S Eis U θ
      (hmerE f hf 1).1 (hmerE f hf 1).2.1 hθ f hf (he hω θ hθ) W d G (hWo.mem_nhds h0W)
      hd hdne hGd hGE
    have hsm := hGsm 0 h0W e
    have hsum : ∀ g, ∑ i ∈ Finset.range N, b i *
        borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
          (lineJet G 0 e i) g = 0 := by
      intro g
      rw [← borelConstantTerm_sum_mul (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ hμ
        Lb hLc hLb hLrat N b (fun i => lineJet G 0 e i) (fun i => (hsm i).1)
        (fun i a x => by rw [hLrat]; exact (hsm i).2.2.1 a.val x) g]
      have hsumθ : (fun x => ∑ i ∈ Finset.range N, b i * lineJet G 0 e i x) = θ f :=
        (funext hb).symm
      rw [hsumθ, hct f hf, hzero]
      rfl
    have hvan := kpEisensteinConstantTermDetectionKFinite K n r A D c hOpen hπ hA σ hσ ε ω l hEisC hl Eis U hdomE hmerE f hf
      W d G hWo hd hGd hGE hGsm 0 h0W e N b hsum
    exact funext fun g => (hb g).trans (hvan g)

end Cover

/-- The Borel constant term of the exceptional Eisenstein residue and comparison
of its kernel with that of the normalized long intertwining limit. -/
theorem kpExceptionalGlobalKernelKFinite :
    KPExceptionalGlobalKernelKFiniteStatement.{u} := by
  have hRes := kpExceptionalResidueKFiniteStatement_of_inputs.{u}
    kpEisensteinLimitEquivarianceKFinite kpExceptionalConstantTermHolomorphyKFinite
    kpEisensteinConstantTermPrincipleKFinite
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kernel_of_exceptional_bounds _ c hOpen hπ _ _ _ ε μ
    (kpExceptionalUniformBounds K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (kpContinuedConstantTermKFinite K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (kpNormalizedIntertwiningHolomorphyKFinite K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hRes K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) hμ

end Langlands.KazhdanPatterson
