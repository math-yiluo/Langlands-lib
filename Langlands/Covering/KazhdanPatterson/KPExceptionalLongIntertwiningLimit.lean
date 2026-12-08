import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingFactor
import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermAnalysis
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction

/-!
# The normalized long intertwining operator at an exceptional point

At an exceptional quasicharacter `ω` of Kazhdan and Patterson (*Metaplectic forms*, §II.1,
p. 114), the long intertwining integral `M(w₀, ν) f`, divided by the product of the completed
L-functions `Λ_α(n(νᵢ - νⱼ))` (Tate's normalization) of the root characters over all positive
roots, has a limit as `ν → 0`. This module derives that limit from the holomorphy of the
L-normalized intertwining integrals near the closed positive chamber
(`KPNormalizedIntertwiningHolomorphyProperties`).

The analytic core is `exists_tendsto_inv_prod_mul_of_eq_mul`. Let the reciprocals of the `Λ_α`
agree, wherever `Λ_α` is holomorphic, with analytic germs `g_α` near `0` and `c_α` near `1`. If
`(∏_α Λ_α(1 + z_α(ν))) I(ν) = (∏_α Λ_α(z_α(ν))) h(ν)` with `I` continuous on `U` and `h`
continuous near `0`, then `(∏_α Λ_α(z_α(ν)))⁻¹ I(ν)` tends to `(∏_α c_α(1)) h(0)` as `ν → 0`
through the points of `U` at which every `Λ_α` is holomorphic at `z_α(ν)`. The cover-level
result is the proposition `KPExceptionalLongIntertwiningLimit`, proved by
`kpExceptionalLongIntertwiningLimit`.
-/

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Analysis

/-- A meromorphic function that is not identically zero near `a`, and whose reciprocal agrees
near `a` with a function continuous at `a` wherever it is holomorphic, does not vanish at the
points near `a` at which it is holomorphic. -/
theorem eventually_ne_zero_of_eq_inv {Λ g : ℂ → ℂ} {a : ℂ} (hmer : MeromorphicAt Λ a)
    (hnot : ¬ ∀ᶠ s in 𝓝[≠] a, Λ s = 0) (hg : ContinuousAt g a)
    (hgΛ : ∀ᶠ s in 𝓝 a, AnalyticAt ℂ Λ s → g s = (Λ s)⁻¹) :
    ∀ᶠ s in 𝓝 a, AnalyticAt ℂ Λ s → Λ s ≠ 0 := by
  have hne : ∀ᶠ s in 𝓝[≠] a, Λ s ≠ 0 :=
    hmer.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot
  have hpt : AnalyticAt ℂ Λ a → Λ a ≠ 0 := by
    intro han h0
    have h1 : ∀ᶠ s in 𝓝[≠] a, Λ s * g s = 1 := by
      filter_upwards [hne, hmer.eventually_analyticAt, nhdsWithin_le_nhds hgΛ] with s hs han' hgs
      rw [hgs han', mul_inv_cancel₀ hs]
    have h2 : Tendsto (fun s => Λ s * g s) (𝓝[≠] a) (𝓝 (Λ a * g a)) :=
      (han.continuousAt.mul hg).continuousWithinAt.tendsto
    rw [h0, zero_mul] at h2
    have h3 : Tendsto (fun s => Λ s * g s) (𝓝[≠] a) (𝓝 1) :=
      tendsto_const_nhds.congr' (h1.mono fun s hs => hs.symm)
    exact one_ne_zero (tendsto_nhds_unique h3 h2)
  filter_upwards [eventually_nhdsWithin_iff.mp hne] with s hs han
  by_cases hsa : s = a
  · rw [hsa] at han ⊢
    exact hpt han
  · exact hs hsa

private theorem inv_mul_eq_inv_mul_of_mul_eq {A B x y : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : A * x = B * y) : B⁻¹ * x = A⁻¹ * y := by
  rw [inv_mul_eq_iff_eq_mul₀ hB, mul_left_comm, ← h, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]

variable {r : ℕ} {n : ℕ} [NeZero n]

/-- Let `Λ i j` (`i < j`) be meromorphic on `ℂ`, not identically zero near any point, with
reciprocals that agree near `0` and near `1` with analytic functions wherever `Λ i j` is
holomorphic. Let `I` be continuous on the open set `U`, and `h` continuous on a neighbourhood
`W` of `0`, with `(∏_{i<j} Λ i j (1 + n(νᵢ - νⱼ))) I(ν) = (∏_{i<j} Λ i j (n(νᵢ - νⱼ))) h(ν)` at the
points `ν ∈ W ∩ U` at which all these values of the `Λ i j` are analytic. Then
`(∏_{i<j} Λ i j (n(νᵢ - νⱼ)))⁻¹ I(ν)` has a limit as `ν → 0` through the points of `U` at which
every `Λ i j` is analytic at `n(νᵢ - νⱼ)`. -/
theorem exists_tendsto_inv_prod_mul_of_eq_mul {Λ : Fin r → Fin r → ℂ → ℂ}
    (hmer : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    (hnot : ∀ i j : Fin r, i < j → ∀ a : ℂ, ¬ ∀ᶠ s in 𝓝[≠] a, Λ i j s = 0)
    (h0 : ∀ i j : Fin r, i < j → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ s in 𝓝 0, AnalyticAt ℂ (Λ i j) s → g s = (Λ i j s)⁻¹)
    (h1 : ∀ i j : Fin r, i < j → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ s in 𝓝 1, AnalyticAt ℂ (Λ i j) s → g s = (Λ i j s)⁻¹)
    {U : Set (Fin r → ℂ)} (hU : IsOpen U) {I : (Fin r → ℂ) → ℂ} (hI : ContinuousOn I U)
    {W : Set (Fin r → ℂ)} (hW : W ∈ 𝓝 0) {h : (Fin r → ℂ) → ℂ} (hh : ContinuousOn h W)
    (hid : ∀ ν ∈ W ∩ U,
      (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        AnalyticAt ℂ (Λ p.1 p.2) (n * (ν p.1 - ν p.2)) ∧
          AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2))) →
      (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * I ν =
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (n * (ν p.1 - ν p.2))) * h ν) :
    ∃ L : ℂ, Tendsto (fun ν : Fin r → ℂ =>
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * I ν)
      (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0)
      (𝓝 L) := by
  set Pos := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2) with hPos
  have hmemPos : ∀ p ∈ Pos, p.1 < p.2 := fun p hp => (Finset.mem_filter.mp hp).2
  have hnz : ∀ p : Fin r × Fin r, p.1 < p.2 → ∀ a : ℂ, (∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ s in 𝓝 a, AnalyticAt ℂ (Λ p.1 p.2) s → g s = (Λ p.1 p.2 s)⁻¹) →
      ∀ᶠ s in 𝓝 a, AnalyticAt ℂ (Λ p.1 p.2) s → Λ p.1 p.2 s ≠ 0 := by
    rintro p hp a ⟨g, hg, hgΛ⟩
    exact eventually_ne_zero_of_eq_inv ((hmer _ _ hp) a (Set.mem_univ a)) (hnot _ _ hp a)
      hg.continuousAt hgΛ
  choose! c hc hcΛ using h1
  have hzc : ∀ p : Fin r × Fin r, Continuous (fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2)) :=
    fun p => by fun_prop
  have hz1c : ∀ p : Fin r × Fin r,
      Continuous (fun ν : Fin r → ℂ => 1 + (n : ℂ) * (ν p.1 - ν p.2)) :=
    fun p => by fun_prop
  have hz0 : ∀ p : Fin r × Fin r,
      Tendsto (fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2)) (𝓝 0) (𝓝 0) := by
    intro p
    simpa using (hzc p).tendsto (0 : Fin r → ℂ)
  have hz1 : ∀ p : Fin r × Fin r,
      Tendsto (fun ν : Fin r → ℂ => 1 + (n : ℂ) * (ν p.1 - ν p.2)) (𝓝 0) (𝓝 1) := by
    intro p
    simpa using (hz1c p).tendsto (0 : Fin r → ℂ)
  -- The conditions holding at every point close to `0`.
  set P : (Fin r → ℂ) → Prop := fun ν => W ∈ 𝓝 ν ∧ ∀ p ∈ Pos,
      AnalyticAt ℂ (c p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
      (AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) →
        Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)) ≠ 0 ∧
          c p.1 p.2 (1 + n * (ν p.1 - ν p.2)) = (Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))⁻¹) ∧
      (AnalyticAt ℂ (Λ p.1 p.2) (n * (ν p.1 - ν p.2)) → Λ p.1 p.2 (n * (ν p.1 - ν p.2)) ≠ 0)
    with hPdef
  have hP : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), P ν := by
    refine (eventually_mem_nhds_iff.mpr hW).and ?_
    refine (eventually_all_finset Pos).mpr fun p hp => ?_
    have hp' := hmemPos p hp
    have hnz1 := hnz p hp' 1 ⟨c p.1 p.2, hc _ _ hp', hcΛ _ _ hp'⟩
    have hnz0 := hnz p hp' 0 (h0 _ _ hp')
    filter_upwards [(hz1 p).eventually (hc _ _ hp').eventually_analyticAt,
      (hz1 p).eventually ((hcΛ _ _ hp').and hnz1), (hz0 p).eventually hnz0] with ν ha hb hd
    exact ⟨ha, fun han => ⟨hb.2 han, hb.1 han⟩, hd⟩
  set V := interior {ν | P ν} with hVdef
  have hVo : IsOpen V := isOpen_interior
  have h0V : (0 : Fin r → ℂ) ∈ V := mem_interior_iff_mem_nhds.mpr hP
  have hPV : ∀ ν ∈ V, P ν := fun ν hν => (interior_subset hν : ν ∈ {ν | P ν})
  set Dom := {ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    with hDomdef
  have hDomo : IsOpen Dom := by
    have h := isOpen_setOf_forall_analyticAt_affine n 0 Λ
    simp only [zero_add] at h
    exact hU.inter h
  set G := {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}
    with hGdef
  have hGd : Dense G := dense_setOf_forall_analyticAt_affine n 1 hmer
  set F : (Fin r → ℂ) → ℂ := fun ν =>
    (∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * I ν with hFdef
  set N : (Fin r → ℂ) → ℂ := fun ν =>
    (∏ p ∈ Pos, c p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * h ν with hNdef
  have hcontN : ∀ ν ∈ V, ContinuousAt N ν := by
    intro ν hν
    obtain ⟨hWν, hPν⟩ := hPV ν hν
    have hprod : ContinuousAt (fun ν : Fin r → ℂ =>
        ∏ p ∈ Pos, c p.1 p.2 (1 + n * (ν p.1 - ν p.2))) ν :=
      tendsto_finsetProd _ fun p hp =>
        (hPν p hp).1.continuousAt.comp
          (f := fun ν : Fin r → ℂ => 1 + (n : ℂ) * (ν p.1 - ν p.2)) (hz1c p).continuousAt
    exact hprod.mul (hh.continuousAt hWν)
  have hcontF : ∀ ν ∈ Dom ∩ V, ContinuousAt F ν := by
    rintro ν ⟨hD, hν⟩
    obtain ⟨-, hPν⟩ := hPV ν hν
    have hprod : ContinuousAt (fun ν : Fin r → ℂ =>
        ∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2))) ν :=
      tendsto_finsetProd _ fun p hp =>
        (hD.2 _ _ (hmemPos p hp)).continuousAt.comp
          (f := fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2)) (hzc p).continuousAt
    have hne : ∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hPν p hp).2.2 (hD.2 _ _ (hmemPos p hp))
    exact (hprod.inv₀ hne).mul (hI.continuousAt (hU.mem_nhds hD.1))
  have heqS : Set.EqOn F N (Dom ∩ V ∩ G) := by
    rintro ν ⟨⟨hD, hν⟩, hG⟩
    obtain ⟨hWν, hPν⟩ := hPV ν hν
    have hid' := hid ν ⟨mem_of_mem_nhds hWν, hD.1⟩ fun p hp =>
      ⟨hD.2 _ _ (hmemPos p hp), hG _ _ (hmemPos p hp)⟩
    have hA : ∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => ((hPν p hp).2.1 (hG _ _ (hmemPos p hp))).1
    have hB : ∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hPν p hp).2.2 (hD.2 _ _ (hmemPos p hp))
    have hC : ∏ p ∈ Pos, c p.1 p.2 (1 + n * (ν p.1 - ν p.2)) =
        (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p hp => ((hPν p hp).2.1 (hG _ _ (hmemPos p hp))).2
    change (∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * I ν =
      (∏ p ∈ Pos, c p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * h ν
    rw [hC]
    exact inv_mul_eq_inv_mul_of_mul_eq hA hB hid'
  have heq : Set.EqOn F N (Dom ∩ V) :=
    heqS.of_subset_closure (fun ν hν => (hcontF ν hν).continuousWithinAt)
      (fun ν hν => (hcontN ν hν.2).continuousWithinAt) Set.inter_subset_left
      (hGd.open_subset_closure_inter (hDomo.inter hVo))
  refine ⟨N 0, ?_⟩
  refine ((hcontN 0 h0V).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds h0V)] with ν hD hν
  exact (heq ⟨hD, hν⟩).symm

end Analysis

section Cover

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
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- Existence of the normalized long intertwining operator at an exceptional point, for the cover
given by `D` with the lift `σ` of the rational points and the measure `μ` on `𝔸_K`. Assume the
holomorphy of the L-normalized continued intertwining integrals
(`KPNormalizedIntertwiningHolomorphyProperties`) and that `μ` is an additive Haar measure with
`meas(𝔸_K / K) = 1`. Let `ω` be an exceptional quasicharacter of `kpPowerCenterPreimage D c`
extending `ε`, with real exponent `λ`, root characters `χ i j` (`i < j`) and their completed
L-functions `Λ i j`. Let `Iw ν f` be a continuation of the long intertwining integral: where
`λ + Re ν - ρ` lies in the open dominant chamber, `I_{w₀} (F ν) g = ‖t‖^{w₀ν} Iw ν f g` for the
longest permutation `w₀ = Fin.revPerm`, the flat family `F` through `f ∈ 𝓕₀(ω)` and the diagonal
`t` of an Iwasawa factorization of the image of `g`, and `ν ↦ Iw ν f g` is meromorphic with
domain of holomorphy `U`. Then `Iw` has a residue `Ĩ` at `0` on `𝓕₀(ω)`, normalized by the
`Λ i j` as in `IsKPExceptionalResidue`. -/
def KPExceptionalLongIntertwiningLimit : Prop :=
  KPNormalizedIntertwiningHolomorphyProperties D c hOpen hπ hA σ hσ ε →
  IsCovolumeOneAdeleHaar μ →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Iw : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                Fin.revPerm (F ν) g =
              borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) U) →
      ∃ Ĩ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Iw U Ĩ

theorem kpExceptionalLongIntertwiningLimit :
    KPExceptionalLongIntertwiningLimit D c hOpen hπ hA σ hσ ε μ := by
  intro hNIH hμ ω l hEis hl hω χ hχ Λ hΛ Iw U hIw hmer
  refine ⟨fun f g => limUnder
      (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0)
      (fun ν : Fin r → ℂ =>
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Iw ν f g),
    fun f hf g => tendsto_nhds_limUnder ?_⟩
  have hrev : ∀ ν : Fin r → ℂ,
      (fun i => ν ((Fin.revPerm : Equiv.Perm (Fin r))⁻¹ i)) = fun i => ν (Fin.rev i) := by
    intro ν
    funext i
    simp [Equiv.Perm.inv_def, Fin.revPerm_symm]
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
  obtain ⟨W, hW, hWh⟩ := hNIH μ hμ ω l hEis hl χ hχ Λ hΛ Fin.revPerm f hf
    (fun ν g => Iw ν f g) U (fun g => hmer f hf g)
    (fun ν hν F hF g t ht => by
      have := hIw ν hν f hf F hF g t ht
      rwa [← hrev] at this) 0 hcham
  obtain ⟨h, hh, hid⟩ := hWh g
  have hfilter : (Finset.univ.filter (fun p : Fin r × Fin r =>
      p.1 < p.2 ∧ (Fin.revPerm : Equiv.Perm (Fin r)) p.2 < Fin.revPerm p.1)) =
      Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2) := by
    refine Finset.filter_congr fun p _ => ?_
    simp [Fin.rev_lt_rev]
  rw [hfilter] at hid
  have hm := hmer f hf g
  have hIc : ContinuousOn (fun ν => Iw ν f g) U := by
    have := (hm.2.2.1 (ContinuousLinearMap.id ℂ ℂ)).continuousOn
    simpa using this
  refine exists_tendsto_inv_prod_mul_of_eq_mul (fun i j hij => (hΛ i j hij).1)
    (fun i j hij a => (hΛ i j hij).not_eventually_eq_zero a)
    (fun i j hij => hω.exists_analyticAt_inv_completedLFunction hl hij (hχ i j hij) (hΛ i j hij))
    (fun i j hij => ?_) hm.1 hIc hW hh.continuousOn hid
  have hβ := HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles
    (hω.norm_rootCharacter hl hij (hχ i j hij))
  refine (hΛ i j hij).exists_analyticAt_inv_eq hβ ?_
  have hji : (i.val : ℝ) < j.val := by exact_mod_cast hij
  simp only [Complex.one_re]
  linarith

end Cover

end Langlands.KazhdanPatterson
