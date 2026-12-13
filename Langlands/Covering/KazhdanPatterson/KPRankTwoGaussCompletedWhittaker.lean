import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussWhittakerControl

/-! # Local control from the completed rank-two Whittaker coefficient -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic Langlands.Global
open Langlands.GeneralLinear Langlands.Automorphic
open scoped Manifold NNReal NumberField

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
variable {D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A}
variable {c : ℤ}

local notation "P" => Fin 2 → ℂ
local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "‖" x "‖ᵢ" => (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)

private theorem rankTwo_lt {i j : Fin 2} (h : i < j) : i = 0 ∧ j = 1 := by
  constructor <;> apply Fin.ext <;> omega

private theorem forall_rankTwo_positive_root {p : Fin 2 → Fin 2 → Prop} :
    (∀ i j : Fin 2, i < j → p i j) ↔ p 0 1 := by
  constructor
  · exact fun h => h 0 1 (by decide)
  · intro h i j hij
    obtain ⟨rfl, rfl⟩ := rankTwo_lt hij
    exact h

/-- In rank two the completed Whittaker coefficient at the identity is the
raw coefficient times the completed L-factor at `1 + n(ν₀ - ν₁)`. -/
def kpRankTwoCompletedWhittaker (n : ℕ) (Λ : ℂ → ℂ) (W : P → ℂ) (ν : P) : ℂ :=
  Λ (1 + (n : ℂ) * kpRankTwoRootGap ν) * W ν

/-- The parameter domain of the exceptional Whittaker limit in rank two. -/
def kpRankTwoCompletedWhittakerDomain (n : ℕ) (Λ : ℂ → ℂ) (U : Set P) : Set P :=
  {ν ∈ U | AnalyticAt ℂ Λ ((n : ℂ) * kpRankTwoRootGap ν) ∧
    AnalyticAt ℂ Λ (1 + (n : ℂ) * kpRankTwoRootGap ν)}

private theorem completedL_local_presentation {χ : HeckeCharacter K} {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) (z₀ : ℂ) :
    ∃ (m : ℕ) (h : ℂ → ℂ), AnalyticAt ℂ h z₀ ∧
      ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ Λ z → (z - z₀) ^ m * Λ z = h z := by
  let e := heckeCompletedLFunctionPoles_proof K χ Λ hΛ z₀
  by_cases he : (∀ x : Ideles K, (χ.onIdeles x : ℂ) * ‖x‖ᵢ ^ z₀ = 1) ∨
      (∀ x : Ideles K, (χ.onIdeles x : ℂ) * ‖x‖ᵢ ^ z₀ = ‖x‖ᵢ)
  · obtain ⟨h, hh, _, hclear⟩ := e.1 he
    exact ⟨1, h, hh, by simpa only [pow_one] using hclear⟩
  · obtain ⟨h, hh, hclear⟩ := e.2 (fun h => he (Or.inl h)) (fun h => he (Or.inr h))
    exact ⟨0, h, hh, by simpa only [pow_zero, one_mul] using hclear⟩

private theorem isMeromorphicOn_completedL_affine {χ : HeckeCharacter K} {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) (b : ℂ) :
    IsMeromorphicOn 𝓘(ℂ, P) (fun ν => Λ (b + (n : ℂ) * kpRankTwoRootGap ν))
      {ν | AnalyticAt ℂ Λ (b + (n : ℂ) * kpRankTwoRootGap ν)} := by
  let t (ν : P) := b + (n : ℂ) * kpRankTwoRootGap ν
  have ht : Differentiable ℂ t :=
    (kpRankTwoRootGap.toContinuousLinearMap.differentiable.const_mul _).const_add _
  have hdomain : {ν | AnalyticAt ℂ Λ (t ν)} =
      {ν : P | ∀ i j : Fin 2, i < j → AnalyticAt ℂ Λ (b + n * (ν i - ν j))} := by
    ext ν
    exact (forall_rankTwo_positive_root
      (p := fun i j => AnalyticAt ℂ Λ (b + (n : ℂ) * (ν i - ν j)))).symm
  rw [isMeromorphicOn_iff]
  refine ⟨hdomain.symm ▸ isOpen_setOf_forall_analyticAt_affine n b (fun _ _ => Λ),
    hdomain.symm ▸ dense_setOf_forall_analyticAt_affine n b (fun _ _ _ => hΛ.1),
    fun ν hν => ((hν : AnalyticAt ℂ Λ (t ν)).differentiableAt.comp ν (ht ν)).differentiableWithinAt,
    fun ν₀ => ?_⟩
  obtain ⟨m, h, hh, hclear⟩ := completedL_local_presentation hΛ (t ν₀)
  have hnear := (ht.continuous.tendsto ν₀).eventually (hh.eventually_analyticAt.and hclear)
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hnear
  let d (ν : P) := (t ν - t ν₀) ^ m
  have hd : Differentiable ℂ d := (ht.sub_const _).pow _
  have htnz : ∃ ν : P, t ν ≠ t ν₀ := by
    by_contra! hzero
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    apply hn
    have he := (hzero (Pi.single 0 1)).trans (hzero 0).symm
    simpa [t, kpRankTwoRootGap] using he
  obtain ⟨ν, hν⟩ := htnz
  have hBmem : ν₀ ∈ Metric.ball ν₀ r := Metric.mem_ball_self hr
  refine ⟨Metric.ball ν₀ r, Metric.isOpen_ball, (convex_ball ν₀ r).isConnected ⟨ν₀, hBmem⟩,
    hBmem, d, h ∘ t, hd.differentiableOn, ?_, ?_, ?_⟩
  · exact exists_ne_zero_of_isOpen_subset hd.differentiableOn isOpen_univ isPreconnected_univ
      ⟨ν, mem_univ _, pow_ne_zero m (sub_ne_zero.mpr hν)⟩
      Metric.isOpen_ball (subset_univ _) ⟨ν₀, hBmem⟩
  · exact fun x hx => ((hB hx).1.differentiableAt.comp x (ht x)).differentiableWithinAt
  · exact fun x hx => (hB hx.2).2 hx.1

private theorem isMeromorphicOn_inv_of_entire {M : P → ℂ}
    (hM : Differentiable ℂ M) (hM₀ : M 0 ≠ 0) :
    IsMeromorphicOn 𝓘(ℂ, P) M⁻¹ {ν | M ν ≠ 0} := by
  rw [isMeromorphicOn_iff]
  refine ⟨isOpen_ne_fun hM.continuous continuous_const, ?_,
    hM.differentiableOn.inv (fun _ hν => hν), fun ν => ?_⟩
  · intro ν
    simpa only [univ_inter] using subset_closure_inter_ne_zero hM.differentiableOn
      isOpen_univ isPreconnected_univ ⟨0, mem_univ _, hM₀⟩ isOpen_univ (subset_refl univ)
      (mem_univ ν)
  · exact ⟨univ, isOpen_univ, isConnected_univ, mem_univ ν, M, fun _ => 1,
      hM.differentiableOn, ⟨0, mem_univ _, hM₀⟩, differentiableOn_const 1,
      fun x hx => mul_inv_cancel₀ hx.1⟩

private theorem bounded_completedWhittaker_mul_rootGap
    {χ : HeckeCharacter K} {Λ : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ)
    {V : Set P} {Q M : P → ℂ} {L : ℂ}
    (hV : ∀ ν ∈ V, AnalyticAt ℂ Λ ((n : ℂ) * kpRankTwoRootGap ν))
    (hroot : ∀ x : Ideles K, (χ.onIdeles x : ℂ) = ‖x‖ᵢ)
    (hM : ContinuousAt M (0 : P)) (hM₀ : M 0 ≠ 0)
    (hlimit : Tendsto (fun ν => (Λ ((n : ℂ) * kpRankTwoRootGap ν))⁻¹ * Q ν)
      (𝓝[V] (0 : P)) (𝓝 L)) :
    ∃ C : ℝ, ∀ᶠ ν in 𝓝[V] (0 : P), ‖kpRankTwoRootGap ν * (Q * M⁻¹) ν‖ ≤ C := by
  let t (ν : P) := (n : ℂ) * kpRankTwoRootGap ν
  have ht : Tendsto t (𝓝[V] (0 : P)) (𝓝 0) := by
    have hcont : Continuous t := continuous_const.mul kpRankTwoRootGap.toContinuousLinearMap.continuous
    have ht' : Tendsto t (𝓝[V] (0 : P)) (𝓝 (t 0)) := hcont.continuousAt.continuousWithinAt
    simpa only [t, map_zero, mul_zero] using ht'
  obtain ⟨a, ha, ha₀, hclear⟩ := (heckeCompletedLFunctionPoles_proof K χ Λ hΛ 0).1
    (Or.inr (by simpa only [Complex.cpow_zero, mul_one] using hroot))
  have hclear' : ∀ᶠ ν in 𝓝[V] (0 : P), t ν * Λ (t ν) = a (t ν) := by
    filter_upwards [ht.eventually hclear, self_mem_nhdsWithin] with ν hν hνV
    simpa only [sub_zero] using hν (hV ν hνV)
  have hne : ∀ᶠ ν in 𝓝[V] (0 : P), Λ (t ν) ≠ 0 := by
    filter_upwards [hclear', ht.eventually (ha.continuousAt.eventually_ne ha₀)] with ν hν hνa
    exact right_ne_zero_of_mul (hν.trans_ne hνa)
  let L' := (n : ℂ)⁻¹ * (a 0 * L) * (M 0)⁻¹
  have hlim : Tendsto (fun ν => kpRankTwoRootGap ν * (Q * M⁻¹) ν) (𝓝[V] (0 : P)) (𝓝 L') := by
    refine ((((ha.continuousAt.tendsto.comp ht).mul hlimit).const_mul (n : ℂ)⁻¹).mul
      (hM.continuousWithinAt.inv₀ hM₀)).congr' ?_
    filter_upwards [hclear', hne] with ν hν hνne
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply]
    rw [← hν, ← mul_assoc (kpRankTwoRootGap ν)]
    congr 1
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    dsimp only [t] at hνne ⊢
    field_simp [hn, hνne]
  exact ⟨‖L'‖ + 1, (hlim.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩

/-- The rank-two regularity and exceptional limit for a completed coefficient suffice
for local comparison, independently of the choice of section space. -/
theorem hasKPRankTwoGaussLocalComparison_of_rankTwoControl
    [IsPrincipalIdealRing R[K, S]] {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin 2 → ℝ}
    (hl : IsKPEisensteinExponent D c ω l)
    (hroot : IsKPRootPowerHeckeCharacter D c ω 0 1 (kpGaussRootCharacter n χ))
    {Λ : ℂ → ℂ} (hΛ : (kpGaussRootCharacter n χ).IsCompletedLFunction Λ)
    {G : ℂ → ℂ} {H M W : P → ℂ} {U : Set P}
    (hW : IsMeromorphicOn 𝓘(ℂ, P) W U)
    (hH : Differentiable ℂ H)
    (hM : Differentiable ℂ M) (hM₀ : M 0 ≠ 0)
    (hcompare : ∀ ν ∈ kpRankTwoCompletedWhittakerDomain n Λ U,
      IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        H ν * kpRankTwoCompletedWhittaker n Λ W ν = M ν * G (kpRankTwoRootGap ν))
    (hregular : l 1 ≤ l 0 →
      (¬ ∀ x : Ideles K, ((kpGaussRootCharacter n χ).onIdeles x : ℂ) = ‖x‖ᵢ) →
      ∃ V ∈ 𝓝 (0 : P), ∃ g : P → ℂ, DifferentiableOn ℂ g V ∧
        EqOn (kpRankTwoCompletedWhittaker n Λ W) g (V ∩ kpRankTwoCompletedWhittakerDomain n Λ U))
    (hlimit : IsKPAdelicExceptionalCharacter D c ω → ∃ L : ℂ,
      Tendsto (fun ν => (Λ ((n : ℂ) * kpRankTwoRootGap ν))⁻¹ *
          kpRankTwoCompletedWhittaker n Λ W ν)
        (𝓝[kpRankTwoCompletedWhittakerDomain n Λ U] (0 : P)) (𝓝 L)) :
    HasKPRankTwoGaussLocalComparison G σ
      (kpGaussRootCharacter n χ = HeckeCharacter.normPower K 1) := by
  let V := kpRankTwoCompletedWhittakerDomain n Λ U ∩ {ν | M ν ≠ 0}
  have hL₀ : IsMeromorphicOn 𝓘(ℂ, P) (fun ν => Λ ((n : ℂ) * kpRankTwoRootGap ν))
      {ν | AnalyticAt ℂ Λ ((n : ℂ) * kpRankTwoRootGap ν)} := by
    simpa only [zero_add] using isMeromorphicOn_completedL_affine (n := n) hΛ 0
  have hL₁ := isMeromorphicOn_completedL_affine (n := n) hΛ 1
  have hInv := isMeromorphicOn_inv_of_entire hM hM₀
  have hHmero : IsMeromorphicOn 𝓘(ℂ, P) H univ := isMeromorphicOn_iff.mpr
    ⟨isOpen_univ, dense_univ, hH.differentiableOn, fun ν =>
      ⟨univ, isOpen_univ, isConnected_univ, mem_univ ν, fun _ => 1, H, differentiableOn_const 1,
        ⟨ν, mem_univ ν, one_ne_zero⟩, hH.differentiableOn, fun _ _ => one_mul _⟩⟩
  have hVo : IsOpen V := (hW.1.inter (hL₀.1.inter hL₁.1)).inter hInv.1
  have hVd : Dense V := (hW.2.1.inter_of_isOpen_right
    (hL₀.2.1.inter_of_isOpen_right hL₁.2.1 hL₁.1) (hL₀.1.inter hL₁.1)).inter_of_isOpen_right
    hInv.2.1 hInv.1
  have hbase : kpGaussRootCharacter n χ = HeckeCharacter.normPower K 1 ↔
      ∀ x : Ideles K, ((kpGaussRootCharacter n χ).onIdeles x : ℂ) = ‖x‖ᵢ := by
    constructor
    · intro h x
      rw [h, HeckeCharacter.normPower_onIdeles, Complex.cpow_one]
    · intro h
      apply HeckeCharacter.ext_onIdeles
      intro x
      rw [h x, HeckeCharacter.normPower_onIdeles, Complex.cpow_one]
  let Q := H * kpRankTwoCompletedWhittaker n Λ W
  refine ⟨Q * M⁻¹, V, ?_, ?_, ?_, ?_⟩
  · exact ((hHmero.mul (hL₁.mul hW)).mul hInv).restrict_domain hVo hVd fun ν hν =>
      ⟨⟨mem_univ _, hν.1.2.2, hν.1.1⟩, hν.2⟩
  · intro ν hν hchamber
    dsimp only [Q, Pi.mul_apply, Pi.inv_apply]
    rw [hcompare ν hν.1 ((kpRankTwoGaussEisensteinChamber_iff hχ hφ hl hroot ν).mp hchamber),
      mul_comm (M ν), mul_inv_cancel_right₀ hν.2]
  · intro hσ hex
    have hlorder : l 1 ≤ l 0 := by
      have hgap := kpGaussRoot_exponent_gap hχ hφ hl hroot (0 : P)
      simp only [Pi.zero_apply, Complex.zero_re, add_zero, map_zero] at hgap
      linarith
    obtain ⟨B, hB, g, hg, heq⟩ := hregular hlorder (fun h => hex (hbase.mpr h))
    let O := B ∩ {ν : P | M ν ≠ 0}
    refine ⟨O, inter_mem hB (hInv.1.mem_nhds hM₀), H * g * M⁻¹,
      (hH.differentiableOn.mul (hg.mono inter_subset_left)).mul
        (hM.differentiableOn.inv fun _ hν => hν.2), ?_⟩
    intro ν hν
    exact congrArg (fun z => H ν * z * (M ν)⁻¹) (heq ⟨hν.1.1, hν.2.1⟩)
  · intro _ hex
    have hnorm := hbase.mp hex
    obtain ⟨L, hL⟩ := hlimit ((kpRankTwo_exceptional_iff_rootCharacter_onIdeles hroot).mpr hnorm)
    have hHt : Tendsto H (𝓝[V] (0 : P)) (𝓝 (H 0)) := hH.continuous.continuousAt.continuousWithinAt
    refine bounded_completedWhittaker_mul_rootGap hΛ (fun _ hν => hν.1.2.1)
      hnorm hM.continuous.continuousAt hM₀
      ((hHt.mul (hL.mono_left (nhdsWithin_mono _ inter_subset_left))).congr' ?_)
    exact Eventually.of_forall fun ν => by simp only [Q, Pi.mul_apply, mul_left_comm]

section Continuation

variable [CompactSpace (AdeleQuotient K)]
variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
variable [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
variable {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
variable {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
variable {hA : ∀ a : A, a ^ n = 1} {ρ : RationalGL K 2 →* D.cocycle.Extension}
variable {hρ : ∀ γ, kpNumberFieldAdelicProjection D (ρ γ) = AdelicGL.rational K 2 γ}
variable {ε : A →* ℂˣ}

local notation "Sections" => kpEisensteinSections D c ρ hOpen hπ hA hρ

/-- The adelic Whittaker coefficient of a function on the rank-two cover at the identity. -/
def kpRankTwoWhittakerAtOne (hOpen : ∀ᶠ v in cofinite,
    IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (ρ : RationalGL K 2 →* D.cocycle.Extension)
    (hρ : ∀ γ, kpNumberFieldAdelicProjection D (ρ γ) = AdelicGL.rational K 2 γ)
    (ψ : AddChar (Adeles K) Circle) (F : D.cocycle.Extension → ℂ) : ℂ :=
  letI := D.adelicTopology
  borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ ρ hA hρ) ψ F 1

local notation "Whittaker" => kpRankTwoWhittakerAtOne hOpen hπ hA ρ hρ

/-- Theorem II.2.3 gives the meromorphic comparison and the control at the origin
when the completed coefficient times `H` equals the Gauss series times `M` on
the convergence chamber. Both factors are entire and `M` is nonzero at the origin.
The exceptional limit uses a residue of the given Eisenstein family. -/
theorem hasKPRankTwoGaussLocalComparison_of_completedWhittaker
    [IsPrincipalIdealRing R[K, S]]
    (hcont : KPEisensteinWhittakerContinuationProperties D c hOpen hπ hA ρ hρ ε)
    {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin 2 → ℝ}
    (hω : IsKPEisensteinCharacter D c ρ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hroot : IsKPRootPowerHeckeCharacter D c ω 0 1 (kpGaussRootCharacter n χ))
    {Λ : ℂ → ℂ} (hΛ : (kpGaussRootCharacter n χ).IsCompletedLFunction Λ)
    {Eis : P → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ} {U : Set P}
    (hEis : ∀ ν : P, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ Sections ω, ∀ F : P → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D ρ (F ν))
    (hEismero : ∀ f ∈ Sections ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, P) (fun ν => Eis ν f g) U)
    {ψ : AddChar (Adeles K) Circle} (hψ : Continuous ψ)
    (hψrat : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψne : ∃ x, ψ x ≠ 1)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ Sections ω)
    (hθ : IsKPAdelicExceptionalCharacter D c ω →
      ∃ θ, IsKPExceptionalResidue D (Sections ω) (fun _ _ => Λ) Eis U θ)
    {G : ℂ → ℂ} {H M : P → ℂ} (hH : Differentiable ℂ H)
    (hM : Differentiable ℂ M) (hM₀ : M 0 ≠ 0)
    (hcompare : ∀ ν ∈ kpRankTwoCompletedWhittakerDomain n Λ U,
      IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        H ν * kpRankTwoCompletedWhittaker n Λ (fun ν => Whittaker ψ (Eis ν f)) ν =
          M ν * G (kpRankTwoRootGap ν)) :
    HasKPRankTwoGaussLocalComparison G σ
      (kpGaussRootCharacter n χ = HeckeCharacter.normPower K 1) := by
  obtain ⟨⟨hW, hregular⟩, hlimit⟩ := hcont ω l hω hl (fun _ _ => kpGaussRootCharacter n χ)
    (forall_rankTwo_positive_root.mpr hroot) (fun _ _ => Λ) (fun _ _ _ => hΛ)
    Eis U hEis hEismero ψ hψ hψrat hψne f hf
  refine hasKPRankTwoGaussLocalComparison_of_rankTwoControl
    hχ hφ hl hroot hΛ hW hH hM hM₀ hcompare ?_ ?_
  · intro hlorder hne
    have hlorder' : ∀ i j : Fin 2, i < j → l j + ((0 : P) j).re ≤ l i + ((0 : P) i).re :=
      forall_rankTwo_positive_root.mpr (by simpa using hlorder)
    have hne' : ∀ i j : Fin 2, i < j → ¬ ∀ x : Ideles K,
        ((kpGaussRootCharacter n χ).onIdeles x : ℂ) *
          ‖x‖ᵢ ^ ((n : ℂ) * ((0 : P) i - (0 : P) j)) = ‖x‖ᵢ :=
      forall_rankTwo_positive_root.mpr (by simpa using hne)
    obtain ⟨B, hB, g, hg, heq⟩ := hregular 0 hlorder' hne'
    refine ⟨B, hB, g, hg, fun ν hν => ?_⟩
    simpa only [kpRankTwo_positive_roots, Finset.prod_singleton, kpRankTwoWhittakerAtOne,
      kpRankTwoCompletedWhittaker, kpRankTwoRootGap, LinearMap.sub_apply, LinearMap.proj_apply] using
      heq ν ⟨hν.1, hν.2.1⟩ (forall_rankTwo_positive_root.mpr hν.2.2.2)
  · intro hex
    obtain ⟨θ, hθ⟩ := hθ hex
    obtain ⟨a, _, _, hL⟩ := hlimit hex θ hθ
    refine ⟨(a : ℂ) * Whittaker ψ (θ f), ?_⟩
    simpa only [kpRankTwo_positive_roots, Finset.prod_singleton, kpRankTwoWhittakerAtOne,
      kpRankTwoCompletedWhittaker, kpRankTwoCompletedWhittakerDomain, kpRankTwoRootGap, LinearMap.sub_apply,
      LinearMap.proj_apply, forall_rankTwo_positive_root] using hL

end Continuation

end Langlands.KazhdanPatterson
