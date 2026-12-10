import Langlands.Covering.KazhdanPatterson.KPHeckeSelectedCompletion
import Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceHaar
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # Selected-place comparison for a normalized adjacent intertwiner -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

private abbrev strip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

private abbrev gap (n : ℕ) {r : ℕ} (i j : Fin r) (ν : Fin r → ℂ) : ℂ :=
  n * (ν i - ν j)

private theorem eventually_adjacent_completed_data {K : Type u} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] {r : ℕ} (l : Fin r → ℝ) {i j : Fin r} (hij : j.val = i.val + 1)
    {χ : HeckeCharacter K} {Λ Λ' E₀ : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ)
    (hΛ' : χ⁻¹.IsCompletedLFunction Λ')
    (hFE : ∀ᶠ z in codiscrete ℂ, Λ z = E₀ z * Λ' (1 - z)) (B : ℝ) :
    ∃ x ∈ kpEisensteinConvergenceSet l, ∀ᶠ ν in 𝓝 x,
      ν ∈ kpEisensteinConvergenceSet l ∧ B < (gap n i j ν).re ∧
      AnalyticAt ℂ Λ (1 + gap n i j ν) ∧ AnalyticAt ℂ Λ' (1 - gap n i j ν) ∧
      Λ' (1 - gap n i j ν) ≠ 0 ∧ Λ (gap n i j ν) = E₀ (gap n i j ν) * Λ' (1 - gap n i j ν) := by
  let z := gap n i j
  have hz : Continuous z := by dsimp [z, gap]; fun_prop
  let U := kpEisensteinConvergenceSet l ∩ {ν | B < (z ν).re}
  have hU : IsOpen U := (isOpen_kpEisensteinConvergenceSet l).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hz))
  obtain ⟨y, hy, hlarge⟩ :=
    exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l (max B 0)
  have hd := hlarge i j hij
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hyU : y ∈ U := by
    refine ⟨hy, ?_⟩
    change B < (z y).re
    simp only [z, gap, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.sub_re]
    exact ((le_max_left B 0).trans_lt hd).trans_le
      (le_mul_of_one_le_left ((le_max_right B 0).trans_lt hd).le hn)
  let d := NormalizedConstantTerm.genericDirection r
  have hne : i ≠ j := by intro e; subst j; omega
  have hd₁ := NormalizedConstantTerm.genericDirection_sub_ne_zero n (NeZero.ne n)
    (p := (i, j)) hne
  have hd₂ := NormalizedConstantTerm.genericDirection_sub_ne_zero n (NeZero.ne n)
    (p := (j, i)) hne.symm
  have hline : Tendsto (fun t : ℂ => y + t • d) (𝓝[≠] (0 : ℂ)) (𝓝 y) := by
    have hc : Continuous (fun t : ℂ => y + t • d) := by fun_prop
    simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzline : Tendsto (fun t : ℂ => z (y + t • d)) (𝓝[≠] (0 : ℂ)) (𝓝[≠] z y) := by
    have hform : (fun t : ℂ => z (y + t • d)) =
        fun t => z y + ((n : ℂ) * (d i - d j)) * t :=
      funext (NormalizedConstantTerm.root_add_smul n (i, j) y d)
    rw [hform]
    exact NormalizedConstantTerm.tendsto_add_mul_nhdsNE (z y) _ hd₁
  have hp := NormalizedConstantTerm.eventually_root_line n (i, j) y d hd₁ 1
    hΛ.1 hΛ.not_eventually_eq_zero
  have hm := NormalizedConstantTerm.eventually_root_line n (j, i) y d hd₂ 1
    hΛ'.1 hΛ'.not_eventually_eq_zero
  have hminus (ν : Fin r → ℂ) : 1 + gap n j i ν = 1 - z ν := by
    dsimp [z, gap]
    ring
  have hFEline := hzline.eventually (hFE.filter_mono (nhdsNE_le_codiscrete (z y)))
  obtain ⟨t, htU, htp, htm, htFE⟩ := ((hline.eventually (hU.mem_nhds hyU)).and
    (hp.and (hm.and hFEline))).exists
  let x := y + t • d
  have hxplus : AnalyticAt ℂ Λ (1 + z x) := htp.1
  have hxminus : AnalyticAt ℂ Λ' (1 - z x) ∧ Λ' (1 - z x) ≠ 0 := by
    change AnalyticAt ℂ Λ' (1 + gap n j i x) ∧ Λ' (1 + gap n j i x) ≠ 0 at htm
    rwa [hminus] at htm
  have hFEopen : IsOpen {s | Λ s = E₀ s * Λ' (1 - s)} := (mem_codiscrete'.mp hFE).1
  have hpcont : Continuous fun ν => (1 : ℂ) + z ν := continuous_const.add hz
  have hmcont : Continuous fun ν => (1 : ℂ) - z ν := continuous_const.sub hz
  have hLcont : ContinuousAt (fun ν => Λ' (1 - z ν)) x :=
    hxminus.1.continuousAt.comp' (f := fun ν => 1 - z ν) hmcont.continuousAt
  refine ⟨x, htU.1, ?_⟩
  filter_upwards [hU.mem_nhds htU, (hpcont.tendsto x).eventually hxplus.eventually_analyticAt,
    (hmcont.tendsto x).eventually hxminus.1.eventually_analyticAt,
    hLcont.eventually_ne hxminus.2, (hz.tendsto x).eventually (hFEopen.mem_nhds htFE)]
    with ν hν hνp hνm hνne hνε
  exact ⟨hν.1, hν.2, hνp, hνm, hνne, hνε⟩

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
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

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "Sections" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)

variable
  (ψ : UnitaryAdditiveCharacter (Adeles K))
  (ψf : ∀ v : FinitePlace K,
    @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology)
  (μf : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

/-- Compare a normalized adjacent flat value with a holomorphic continuation
of the selected-place integral times its simple local normalizing factors. -/
def KPNormalizedFlatAdjacentSelectedStatement : Prop :=
  (∀ x : K, ψ (diagonal K x) = 1) →
  (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) →
  (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
  (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
  ∀ (μ : @Measure (Adeles K) (borel (Adeles K)))
    (N : Equiv.Perm (Fin r) → (E → ℂ) → E → ℂ),
    IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ (i j : Fin r), j.val = i.val + 1 →
  ∀ (χ : Fin r → Fin r → HeckeCharacter K),
    (∀ k m, k < m → IsKPRootPowerHeckeCharacter D c ω k m (χ k m)) →
  ∀ (S : Finset (FinitePlace K)),
    (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 ∧
      (topologicalData v).multiplicativeConductor ((χ i j).finiteComponent v) = 0) →
  ∀ (dR dR' : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC dC' : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData),
    (∀ v, IsRealCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dR v)) →
    (∀ v, IsRealCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dR' v)) →
    (∀ v, IsComplexCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dC v)) →
    (∀ v, IsComplexCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dC' v)) →
  ∀ f ∈ Sections ω, ∀ F : V → E → ℂ, IsFlatBorelFamily P f F →
  ∀ (g : E) (B : ℝ) (J H : V → ℂ), DifferentiableOn ℂ H (strip n l) →
    let b : ℂ := kpSelectedPlaceCovolume K
    let Q := kpSphericalComplementDenominator (χ i j) dR dC S
    let E₀ := kpSelectedHeckeEpsilon ψf μf aR aC (χ i j) S dR dC
    (∀ ν ∈ kpEisensteinConvergenceSet l, B < (gap n i j ν).re →
      letI := D.adelicTopology
      let z := gap n i j ν
      borelIntertwiningIntegral U μ (Equiv.swap i j) (F ν) g =
        b⁻¹ * kpPartialSphericalFactor (χ i j) S z * J ν ∧
      H ν = (Q z / Q (z + 1)) * J ν) →
    ∀ ν ∈ strip n l, N (Equiv.swap i j) (F ν) g = (b⁻¹ * E₀ (gap n i j ν)) * H ν

set_option maxHeartbeats 650000 in
theorem kpNormalizedFlatAdjacentSelected :
    KPNormalizedFlatAdjacentSelectedStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ε := ε) ψ ψf μf aR aC := by
  intro hdiag hψf hψR hψC μ N hN ω l hω hl i j hij χ hχ S hS
    dR dR' dC dC' hdR hdR' hdC hdC' f hf F hF g B J H hH b Q E₀ hmatch
  have hij' : i < j := Fin.lt_def.mpr (by omega)
  obtain ⟨Λ, Λ', B₁, hΛ, hΛ', hFE, hP⟩ := kpHeckeSelectedCompletion ψf μf aR aC ψ
    hdiag hψf hψR hψC (χ i j) S _ ((hχ i j hij').norm_onIdeles hl hij'.ne) hS
    dR dR' dC dC' hdR hdR' hdC hdC'
  let w := Equiv.swap i j
  let z := gap n i j
  let L (k m : Fin r) := if (k, m) = (i, j) then Λ
    else Classical.choose (HeckeCharacter.exists_isCompletedLFunction (χ k m))
  let L' (k m : Fin r) := if (k, m) = (i, j) then Λ'
    else Classical.choose (HeckeCharacter.exists_isCompletedLFunction (χ k m)⁻¹)
  have hL k m (_ : k < m) : (χ k m).IsCompletedLFunction (L k m) := by
    dsimp [L]
    split_ifs with he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hΛ
    · exact Classical.choose_spec (HeckeCharacter.exists_isCompletedLFunction (χ k m))
  have hL' k m (_ : k < m) : (χ k m)⁻¹.IsCompletedLFunction (L' k m) := by
    dsimp [L']
    split_ifs with he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hΛ'
    · exact Classical.choose_spec (HeckeCharacter.exists_isCompletedLFunction (χ k m)⁻¹)
  have hLi : L i j = Λ := by simp [L]
  have hLi' : L' i j = Λ' := by simp [L']
  have hInv : Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1) =
      {(i, j)} := permutationInversions_adjacentSwap hij.symm
  obtain ⟨hNd, hNe⟩ := hN ω l hω hl χ hχ L L' hL hL' w f hf F hF g
  have hz : Differentiable ℂ z := by dsimp [z, gap]; fun_prop
  have hE₀ : Differentiable ℂ E₀ :=
    differentiable_kpSelectedHeckeEpsilon ψf μf aR aC (χ i j) S dR dC
  let G (ν : V) := (b⁻¹ * E₀ (z ν)) * H ν
  have hG : DifferentiableOn ℂ G (strip n l) :=
    ((hE₀.comp hz).differentiableOn.const_mul b⁻¹).mul hH
  obtain ⟨x, hx, hnear⟩ :=
    eventually_adjacent_completed_data (n := n) l hij hΛ hΛ' hFE (max B B₁)
  have hEq : ∀ᶠ ν in 𝓝 x, N w (F ν) g = G ν := by
    filter_upwards [hnear] with ν hν
    obtain ⟨hν, hB, hplus, hminus, hne, hε⟩ := hν
    have hreg : ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
        AnalyticAt ℂ (L p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (L' p.1 p.2) (1 - n * (ν p.1 - ν p.2)) := by
      intro p hp
      rw [hInv, Finset.mem_singleton] at hp
      subst p
      simpa only [hLi, hLi'] using And.intro hplus hminus
    have h := hNe ν hν hreg
    simp only [hInv, Finset.prod_singleton, hLi, hLi'] at h
    obtain ⟨hI, hJ⟩ := hmatch ν hν ((le_max_left _ _).trans_lt hB)
    have heuler := hP (z ν) ((le_max_right _ _).trans_lt hB)
    change Λ (1 + z ν) * _ = Λ' (1 - z ν) * _ at h
    rw [hI, add_comm 1 (z ν)] at h
    apply mul_left_cancel₀ hne
    calc
      Λ' (1 - z ν) * N w (F ν) g =
          b⁻¹ * (Λ (z ν + 1) * kpPartialSphericalFactor (χ i j) S (z ν)) * J ν := by
        rw [← h]
        ring
      _ = Λ' (1 - z ν) * G ν := by
        change Λ (z ν) = E₀ (z ν) * Λ' (1 - z ν) at hε
        change H ν = (Q (z ν) / Q (z ν + 1)) * J ν at hJ
        dsimp only [G]
        rw [heuler, hε, hJ]
        ring
  have han := Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn
    (isOpen_strip n l) (hNd.sub hG)
  have heq : Set.EqOn (fun ν => N w (F ν) g - G ν) 0 (strip n l) :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_strip n l).isPreconnected
      (mem_strip_of_dominant n hx) (hEq.mono fun _ h => sub_eq_zero.mpr h)
  exact fun ν hν => sub_eq_zero.mp (heq hν)

end Langlands.KazhdanPatterson
