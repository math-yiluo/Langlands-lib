import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction

/-!
# From uniform holomorphy to Whittaker coefficients on the compact-finite subspace

Integrate one section at a time using `exists_differentiableOn_borelWhittakerDomainIntegral`.
The residue is identified on the same subspace by uniqueness of the pointwise limit.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set Metric _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open Langlands.Analysis.SeveralComplex
open KTheory GlobalClassFieldTheory.Reciprocity
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v w

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (NormalizedTwoCocycle.Extension.projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- **The reduction.** The uniform analytic properties of the continued Eisenstein series
(`KPEisensteinUniformHolomorphyKFiniteProperties`), together with the limit of the normalizing product
`∏_{i<j} Λ i j (1 + n(ν_i - ν_j))` at an exceptional quasicharacter, give the continuation and the
residue of the Whittaker coefficients (`KPEisensteinWhittakerContinuationKFiniteProperties`). -/
theorem kpEisensteinWhittakerContinuationKFiniteProperties_of_uniform [CompactSpace (AdeleQuotient K)]
    (huni : KPEisensteinUniformHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε)
    (hlim : ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      IsKPAdelicExceptionalCharacter D c ω →
      ∀ χ : Fin r → Fin r → HeckeCharacter K,
        (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
      ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
      ∃ a : ℝ, 0 < a ∧
        Tendsto
          (fun ν : Fin r → ℂ =>
            ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
              Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))
          (𝓝[{ν | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}] 0)
          (𝓝 (a : ℂ))) :
    KPEisensteinWhittakerContinuationKFiniteProperties D c hOpen hπ hA σ hσ ε := by
  intro ω l hω hl χ hχ Λ hΛ
  dsimp only
  intro Eis U hEis hmer ψ hψ hψK hψ1 f hf
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
  have hWLC : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  obtain ⟨L, hLc, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  obtain ⟨ha, hb, hc', hd, he⟩ := huni ω l hω hl χ hχ Λ hΛ Eis U hEis hmer f hf
  have hmer1 := hmer f hf 1
  have hUo : IsOpen U := hmer1.1
  have hUd : Dense U := hmer1.2.1
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  -- The Whittaker coefficient of a continuous invariant function is its domain integral.
  have hW : ∀ φ : D.cocycle.Extension → ℂ, Continuous φ →
      (∀ (γ : RationalGL K r) (g : D.cocycle.Extension), φ (σ γ * g) = φ g) →
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ φ 1 =
        borelWhittakerDomainIntegral L ψ μ φ 1 := by
    intro φ hφc hφi
    exact borelWhittakerCoefficient_eq_patternIntegral _ L ψ hψ hψK φ μ hμ hLc hφc hL
      hLrat (fun x g => by rw [hLrat]; exact hφi _ g) 1
  have hWE : ∀ ν ∈ U,
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
          (Eis ν f) 1 =
        borelWhittakerDomainIntegral L ψ μ (Eis ν f) 1 :=
    fun ν hν => hW _ (ha ν hν).1 (ha ν hν).2
  -- The domains of the normalized identities are dense.
  have hD1 : Dense {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))} :=
    hUd.inter_of_isOpen_left (dense_setOf_forall_analyticAt_affine n 1 hΛm) hUo
  have hD0 : Dense {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} := by
    have h := hUd.inter_of_isOpen_left (dense_setOf_forall_analyticAt_affine n 0 hΛm) hUo
    simp only [zero_add] at h
    exact h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Continuation: holomorphy on `U` and local denominators.
    rw [isMeromorphicOn_iff]
    refine ⟨hUo, hUd, ?_, ?_⟩
    · intro ν₀ hν₀
      obtain ⟨W, hWo, hν₀W, H, heqH, hdiff, -, -⟩ :=
        exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ μ hμ (hb ν₀ hν₀) hUd
          (fun ν hν => (ha ν hν).1) 1
      refine (DifferentiableAt.congr_of_eventuallyEq
        (hdiff.differentiableAt (hWo.mem_nhds hν₀W)) ?_).differentiableWithinAt
      filter_upwards [inter_mem (hWo.mem_nhds hν₀W) (hUo.mem_nhds hν₀)] with ν hν
      rw [hWE ν hν.2, heqH ν hν]
    · intro s₀
      obtain ⟨d, hda, hdne, hunif⟩ := hc' s₀
      obtain ⟨W, hWo, hs₀W, H, heqH, hdiff, -, -⟩ :=
        exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ μ hμ hunif hUd
          (fun ν hν => continuous_const.mul (ha ν hν).1) 1
      obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (hWo.mem_nhds hs₀W) hda.eventually_analyticAt)
      refine ⟨ball s₀ ε₁, isOpen_ball, (convex_ball s₀ ε₁).isConnected (nonempty_ball.2 hε₁),
        mem_ball_self hε₁, d, fun ν => borelWhittakerDomainIntegral L ψ μ (H ν) 1, ?_, ?_,
        hdiff.mono fun z hz => (hball hz).1, ?_⟩
      · intro z hz
        exact (hball hz).2.differentiableAt.differentiableWithinAt
      · by_contra hcon
        apply hdne
        filter_upwards [ball_mem_nhds s₀ hε₁] with z hz
        by_contra h
        exact hcon ⟨z, hz, h⟩
      · intro z hz
        rw [hWE z hz.1, ← borelWhittakerDomainIntegral_const_mul,
          heqH z ⟨(hball hz.2).1, hz.1⟩]
  · -- Holomorphy of the normalized coefficient in the closed positive chamber.
    intro ν₀ hdom hT
    obtain ⟨W, hWo, hν₀W, H, heqH, hdiff, -, -⟩ :=
      exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ μ hμ (hd ν₀ hdom hT) hD1
        (fun ν hν => continuous_const.mul (ha ν hν.1).1) 1
    refine ⟨W, hWo.mem_nhds hν₀W, fun ν => borelWhittakerDomainIntegral L ψ μ (H ν) 1, hdiff, ?_⟩
    intro ν hν hanal
    rw [hWE ν hν.2, ← borelWhittakerDomainIntegral_const_mul, heqH ν ⟨hν.1, hν.2, hanal⟩]
  · -- The residue.
    intro hexc θ hθ
    obtain ⟨a, ha0, hPa⟩ := hlim ω l hω hl hexc χ hχ Λ hΛ
    obtain ⟨W, hWo, h0W, H, heqH, hdiff, hHd, hHb⟩ :=
      exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ μ hμ (he hexc θ hθ) hD0
        (fun ν hν => continuous_const.mul (ha ν hν.1).1) 1
    have hne := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛm hUd
    set S₀ := {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} with hS₀
    have hevW : ∀ᶠ ν in 𝓝[S₀] (0 : Fin r → ℂ), ν ∈ W ∩ S₀ :=
      Filter.mem_of_superset (inter_mem_nhdsWithin S₀ (hWo.mem_nhds h0W))
        (fun ν hν => ⟨hν.2, hν.1⟩)
    have hc0 : ∀ x, Tendsto (fun ν => H ν x) (𝓝[S₀] 0) (𝓝 (H 0 x)) := fun x =>
      ((hHd x).continuousOn.continuousAt (hWo.mem_nhds h0W)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hθH : θ f = H 0 := by
      funext g
      refine tendsto_nhds_unique (hθ f hf g) ((hc0 g).congr' ?_)
      filter_upwards [hevW] with ν hν
      exact (congrFun (heqH ν hν) g).symm
    have hcl : (0 : Fin r → ℂ) ∈ closure (W ∩ S₀) := by
      rw [mem_closure_iff_nhdsWithin_neBot,
        nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds h0W))]
      exact hne
    have hH0c : Continuous (H 0) :=
      continuous_of_locallyUniform hWo h0W hHd hHb (S := W ∩ S₀)
        (fun ν hν => by rw [← heqH ν hν]; exact continuous_const.mul (ha ν hν.2.1).1) hcl
    have hH0i : ∀ (γ : RationalGL K r) (g : D.cocycle.Extension), H 0 (σ γ * g) = H 0 g := by
      intro γ g
      refine tendsto_nhds_unique (hc0 (σ γ * g)) ((hc0 g).congr' ?_)
      filter_upwards [hevW] with ν hν
      rw [← heqH ν hν]
      simp only [(ha ν hν.2.1).2]
    have hWθ : borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (θ f) 1 = borelWhittakerDomainIntegral L ψ μ (H 0) 1 := by
      rw [hθH]
      exact hW _ hH0c hH0i
    have hPa' : Tendsto
        (fun ν : Fin r → ℂ => ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))
        (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j →
          AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) ∧
            AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}] 0) (𝓝 (a : ℂ)) :=
      hPa.mono_left (nhdsWithin_mono _ fun ν hν i j hij => (hν.2 i j hij).2)
    refine ⟨a, ha0, hPa', ?_⟩
    rw [hWθ]
    have hI : Tendsto (fun ν => borelWhittakerDomainIntegral L ψ μ (H ν) 1)
        (𝓝 (0 : Fin r → ℂ)) (𝓝 (borelWhittakerDomainIntegral L ψ μ (H 0) 1)) :=
      (hdiff.continuousOn.continuousAt (hWo.mem_nhds h0W)).tendsto
    refine (hPa'.mul (hI.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds h0W)]
      with ν hν hνW
    have hν0 : ν ∈ W ∩ S₀ := ⟨hνW, hν.1, fun i j hij => (hν.2 i j hij).1⟩
    rw [hWE ν hν.1, ← heqH ν hν0, borelWhittakerDomainIntegral_const_mul]
    ring

end Cover

/-- **The reduction of Theorem II.2.3, parts 1 and 3, to the uniform properties.** For the cover
of Kazhdan and Patterson built from their Hilbert symbol, the uniform analytic properties of the
continued Eisenstein series (`KPEisensteinUniformHolomorphyKFiniteStatement`) imply the continuation and
the residue of their Whittaker coefficients (`KPEisensteinWhittakerContinuationKFiniteStatement`). The
limit of the normalizing product is `kpWeil_tendsto_normalizingProduct`. -/
theorem kpEisensteinWhittakerContinuationKFiniteStatement_of_uniform
    (h : KPEisensteinUniformHolomorphyKFiniteStatement.{u}) :
    KPEisensteinWhittakerContinuationKFiniteStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  refine kpEisensteinWhittakerContinuationKFiniteProperties_of_uniform _ c hOpen hπ _ _ _ ε
    (h K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) ?_
  intro ω l _ _ hexc χ hχ Λ hΛ
  exact kpWeil_tendsto_normalizingProduct hζ c hc ρ hJ s hs hcoeff ω hexc χ hχ Λ hΛ

end Langlands.KazhdanPatterson
