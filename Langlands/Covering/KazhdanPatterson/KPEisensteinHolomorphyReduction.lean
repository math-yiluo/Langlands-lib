import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleStatement
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence

/-!
# Holomorphy of the normalized Eisenstein series from that of its constant term

This module proves that the holomorphy assertion of Theorem II.1.3 of Kazhdan and Patterson
(`KPEisensteinHolomorphyStatement`) follows from the holomorphy of the normalized constant term
(`KPNormalizedConstantTermHolomorphyStatement`) and the principle of the constant term
(`KPEisensteinConstantTermPrincipleStatement`). The implication is the statement
`KPEisensteinHolomorphyFromInputs`, proved by `kpEisensteinHolomorphyFromInputs`. The module
proves neither input. See the paired Markdown.
-/

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

/-- A finite product of meromorphic functions composed with analytic maps is, near a point `x₀`,
a quotient `a / q` of functions analytic at `x₀`, where `q` vanishes exactly where some factor
fails to be analytic. Precisely: if each `Λ p` is meromorphic at `φ p x₀` and the points where no
`φ p` takes its value at `x₀` accumulate at `x₀`, there are `a`, `q` analytic at `x₀` with `q` not
identically zero near `x₀`, `a = q · ∏ Λ p ∘ φ p` everywhere, `q x ≠ 0` wherever every factor is
analytic, and near `x₀` every factor is analytic wherever `q x ≠ 0`. -/
theorem exists_analyticAt_eq_mul_prod_of_meromorphicAt {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : Finset ι) (Λ : ι → ℂ → ℂ) (φ : ι → E → ℂ) (x₀ : E)
    (hΛ : ∀ p ∈ S, MeromorphicAt (Λ p) (φ p x₀)) (hφ : ∀ p ∈ S, AnalyticAt ℂ (φ p) x₀)
    (hfreq : ∃ᶠ x in 𝓝 x₀, ∀ p ∈ S, φ p x ≠ φ p x₀) :
    ∃ a q : E → ℂ, AnalyticAt ℂ a x₀ ∧ AnalyticAt ℂ q x₀ ∧ (∃ᶠ x in 𝓝 x₀, q x ≠ 0) ∧
      (∀ x, a x = q x * ∏ p ∈ S, Λ p (φ p x)) ∧
      (∀ x, (∀ p ∈ S, AnalyticAt ℂ (Λ p) (φ p x)) → q x ≠ 0) ∧
      (∀ᶠ x in 𝓝 x₀, q x ≠ 0 → ∀ p ∈ S, AnalyticAt ℂ (Λ p) (φ p x)) := by
  classical
  have key : ∀ p, ∃ m : ℕ,
      (p ∈ S → AnalyticAt ℂ (fun z => (z - φ p x₀) ^ m * Λ p z) (φ p x₀)) ∧
      (AnalyticAt ℂ (Λ p) (φ p x₀) → m = 0) := by
    intro p
    by_cases hp : p ∈ S ∧ ¬ AnalyticAt ℂ (Λ p) (φ p x₀)
    · obtain ⟨m, hm⟩ := hΛ p hp.1
      refine ⟨m + 1, fun _ => ?_, fun h => absurd h hp.2⟩
      have hfun : (fun z => (z - φ p x₀) ^ (m + 1) * Λ p z) =
          fun z => (z - φ p x₀) * ((z - φ p x₀) ^ m • Λ p z) := by
        funext z
        rw [smul_eq_mul, pow_succ]
        ring
      rw [hfun]
      exact (analyticAt_id.sub analyticAt_const).mul hm
    · refine ⟨0, fun hS => ?_, fun _ => rfl⟩
      have hfun : (fun z => (z - φ p x₀) ^ 0 * Λ p z) = Λ p := by
        funext z
        rw [pow_zero, one_mul]
      rw [hfun]
      by_contra h
      exact hp ⟨hS, h⟩
  choose N hN using key
  refine ⟨fun x => ∏ p ∈ S, ((φ p x - φ p x₀) ^ N p * Λ p (φ p x)),
    fun x => ∏ p ∈ S, (φ p x - φ p x₀) ^ N p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.analyticAt_fun_prod S fun p hp => ((hN p).1 hp).comp (hφ p hp)
  · exact Finset.analyticAt_fun_prod S fun p hp =>
      (((analyticAt_id.sub analyticAt_const).pow (N p)).comp (hφ p hp) :)
  · refine hfreq.mono fun x hx => Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    exact pow_ne_zero _ (sub_ne_zero.mpr (hx p hp))
  · intro x
    exact Finset.prod_mul_distrib
  · intro x hx
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    rcases eq_or_ne (φ p x) (φ p x₀) with he | he
    · have h0 : N p = 0 := (hN p).2 (he ▸ hx p hp)
      rw [h0, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (sub_ne_zero.mpr he)
  · have hloc : ∀ p ∈ S, ∀ᶠ x in 𝓝 x₀,
        (φ p x - φ p x₀) ^ N p ≠ 0 → AnalyticAt ℂ (Λ p) (φ p x) := by
      intro p hp
      have hcont : Tendsto (φ p) (𝓝 x₀) (𝓝 (φ p x₀)) := (hφ p hp).continuousAt.tendsto
      by_cases hA : AnalyticAt ℂ (Λ p) (φ p x₀)
      · exact (hcont.eventually hA.eventually_analyticAt).mono fun x hx _ => hx
      · have hev := eventually_nhdsWithin_iff.mp (hΛ p hp).eventually_analyticAt
        refine (hcont.eventually hev).mono fun x hx hne => hx ?_
        intro he
        apply hne
        rw [he, sub_self, zero_pow]
        intro h0
        apply hA
        have := (hN p).1 hp
        rw [h0] at this
        simpa only [pow_zero, one_mul] using this
    refine ((Filter.eventually_all_finset S).mpr hloc).mono fun x hx hq p hp => ?_
    exact hx p hp (Finset.prod_ne_zero_iff.mp hq p hp)

/-- The points `ν` at which `1 + n(ν i - ν j)` differs from its value at `ν₀` for every `i < j`
accumulate at `ν₀`. -/
theorem frequently_rootValue_ne {r n : ℕ} [NeZero n] (ν₀ : Fin r → ℂ) :
    ∃ᶠ ν in 𝓝 ν₀, ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
      (1 + n * (ν p.1 - ν p.2) : ℂ) ≠ 1 + n * (ν₀ p.1 - ν₀ p.2) := by
  let v : Fin r → ℂ := fun k => ((k : ℕ) : ℂ)
  have hγ : Tendsto (fun t : ℂ => ν₀ + t • v) (𝓝[≠] 0) (𝓝 ν₀) := by
    have : Tendsto (fun t : ℂ => ν₀ + t • v) (𝓝 0) (𝓝 (ν₀ + (0 : ℂ) • v)) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0)
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hγ.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht p hp heq
  have hpl : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hne : ((p.1 : ℕ) : ℂ) - ((p.2 : ℕ) : ℂ) ≠ 0 := by
    rw [sub_ne_zero, Ne, Nat.cast_inj]
    exact Fin.val_ne_of_ne hpl.ne
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h0 : (n : ℂ) * t * (((p.1 : ℕ) : ℂ) - ((p.2 : ℕ) : ℂ)) = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v] at heq
    linear_combination heq
  rcases mul_eq_zero.mp h0 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hn h
    · exact ht h
  · exact hne h

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- For a cover given by restricted-product cocycle data with finite coefficients, the holomorphy
of the normalized Eisenstein series (`KPEisensteinHolomorphyProperties`) follows from three
inputs: the principle of the constant term, the holomorphy of the normalized constant term
(`KPNormalizedConstantTermHolomorphyProperties`), and the existence of Hecke characters equal to
the root characters. -/
theorem kpEisensteinHolomorphyProperties_of_normalizedConstantTerm
    (hCT : KPEisensteinConstantTermPrincipleStatement.{u, w})
    (hN : KPNormalizedConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε)
    (hχ : ∀ ω : kpPowerCenterPreimage D c →* ℂˣ, IsKPEisensteinCharacter D c σ ε ω →
      ∀ i j : Fin r, i < j → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ) :
    KPEisensteinHolomorphyProperties D c hOpen hπ hA σ hσ ε := by
  classical
  intro ω l hω hl
  refine ⟨hχ ω hω, ?_⟩
  intro χ hχω Λ hΛ Eis U hEis hmer f hf g ν₀ hν₀ hT
  obtain ⟨a, q, ha, hq, hqfreq, haq, hqne, hqev⟩ :=
    exists_analyticAt_eq_mul_prod_of_meromorphicAt
      (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)) (fun p => Λ p.1 p.2)
      (fun p ν => 1 + n * (ν p.1 - ν p.2)) ν₀
      (fun p hp => (hΛ p.1 p.2 (Finset.mem_filter.mp hp).2).1 _ (Set.mem_univ _))
      (fun p _ => by
        have h₁ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) p.1).analyticAt ν₀
        have h₂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) p.2).analyticAt ν₀
        exact analyticAt_const.add (analyticAt_const.mul (h₁.sub h₂)))
      (frequently_rootValue_ne ν₀)
  have hdiv : ∀ ν, q ν ≠ 0 → a ν / q ν =
      ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)) := by
    intro ν hν
    rw [haq ν, mul_div_cancel_left₀ _ hν]
  obtain ⟨W₁, hW₁, hN'⟩ := hN ω l hω hl χ hχω Λ hΛ Eis U hEis hmer f hf ν₀ hν₀ hT
  have hyp : (letI := D.adelicTopology
      ∃ W ∈ 𝓝 ν₀, ∀ g : D.cocycle.Extension, ∃ h : (Fin r → ℂ) → ℂ,
        DifferentiableOn ℂ h W ∧ ∀ ν ∈ W ∩ U, q ν ≠ 0 →
          a ν / q ν * borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
            (Eis ν f) g = h ν) := by
    obtain ⟨W₂, hW₂, hW₂'⟩ := hqev.exists_mem
    refine ⟨W₁ ∩ W₂, Filter.inter_mem hW₁ hW₂, fun g' => ?_⟩
    obtain ⟨h, hh, hh'⟩ := hN' g'
    refine ⟨h, hh.mono Set.inter_subset_left, fun ν hν hqν => ?_⟩
    rw [hdiv ν hqν]
    exact hh' ν ⟨hν.1.1, hν.2⟩ fun i j hij =>
      hW₂' ν hν.1.2 hqν (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  obtain ⟨W, hW, H, hH, hHeq, -⟩ :=
    hCT K n r A D c hOpen hπ hA σ hσ ε ω l hω hl Eis U hEis hmer ν₀ a q ha hq hqfreq f hf hyp
  refine ⟨W, hW, fun ν => H ν g, hH g, fun ν hν hanalytic => ?_⟩
  have hqν : q ν ≠ 0 := hqne ν fun p hp => hanalytic p.1 p.2 (Finset.mem_filter.mp hp).2
  have := hHeq g ν hν hqν
  rwa [hdiv ν hqν] at this

end Properties

/-- The holomorphy assertion of Theorem II.1.3 of Kazhdan and Patterson
(`KPEisensteinHolomorphyStatement`) follows from the holomorphy of the normalized constant term
(`KPNormalizedConstantTermHolomorphyStatement`) and the principle of the constant term
(`KPEisensteinConstantTermPrincipleStatement`). The root characters are Hecke characters by
`kpWeil_exists_isKPRootPowerHeckeCharacter`, and `AdeleQuotient K` is compact by
`compactSpace_adeleQuotient`. -/
theorem kpEisensteinHolomorphyStatement_of_normalizedConstantTerm
    (hN : KPNormalizedConstantTermHolomorphyStatement.{u})
    (hCT : KPEisensteinConstantTermPrincipleStatement.{u, u}) :
    KPEisensteinHolomorphyStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  exact kpEisensteinHolomorphyProperties_of_normalizedConstantTerm _ c hOpen hπ _ _ _ ε hCT
    (hN K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (fun ω hω i j hij => kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff
      hOpen hπ (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε ω hω hij.ne)

/-- The holomorphy assertion of Theorem II.1.3 of Kazhdan and Patterson
(`KPEisensteinHolomorphyStatement`) follows from the holomorphy of the normalized constant term
(`KPNormalizedConstantTermHolomorphyStatement`) and the principle of the constant term
(`KPEisensteinConstantTermPrincipleStatement`), the latter taken with coefficient groups in the
universe of the number field. -/
def KPEisensteinHolomorphyFromInputs : Prop :=
  KPNormalizedConstantTermHolomorphyStatement.{u} →
  KPEisensteinConstantTermPrincipleStatement.{u, u} →
  KPEisensteinHolomorphyStatement.{u}

theorem kpEisensteinHolomorphyFromInputs : KPEisensteinHolomorphyFromInputs.{u} :=
  fun hN hCT => kpEisensteinHolomorphyStatement_of_normalizedConstantTerm hN hCT

end Langlands.KazhdanPatterson
