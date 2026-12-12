import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatAdjacentSelected
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatChamberGluing
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatStarAverage
import Langlands.Covering.KazhdanPatterson.KPStarLongIntertwiningHolomorphy

/-! # Selected-place comparison for an adjacent star intertwiner -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Set
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis.SeveralComplex Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical _root_.Topology

attribute [local instance] trivialCoefficientAction

private abbrev strip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

private abbrev gap (n : ℕ) {r : ℕ} (i j : Fin r) (ν : Fin r → ℂ) : ℂ :=
  n * (ν i - ν j)

private theorem dense_gap_preimage {n r : ℕ} [NeZero n] {i j : Fin r} (hne : i ≠ j)
    {T : Set ℂ} (hT : T ∈ codiscrete ℂ) : Dense ((gap n i j) ⁻¹' T) := by
  intro ν
  let d := NormalizedConstantTerm.genericDirection r
  have hd := NormalizedConstantTerm.genericDirection_sub_ne_zero n (NeZero.ne n) (p := (i, j)) hne
  have hc : Continuous (fun t : ℂ => ν + t • d) := by fun_prop
  have ht : Tendsto (fun t : ℂ => ν + t • d) (𝓝[≠] (0 : ℂ)) (𝓝 ν) := by
    simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  have hg := NormalizedConstantTerm.tendsto_add_mul_nhdsNE (gap n i j ν) _ hd
  have hTe : ∀ᶠ z in codiscrete ℂ, z ∈ T := hT
  filter_upwards [hg.eventually (hTe.filter_mono (nhdsNE_le_codiscrete _))] with t htT
  change (n : ℂ) * ((ν + t • d) i - (ν + t • d) j) ∈ T
  rw [NormalizedConstantTerm.root_add_smul n (i, j) ν d]
  exact htT

private theorem exists_eventually_adjacent_chamber {n r : ℕ} [NeZero n] (l : Fin r → ℝ)
    {i j : Fin r} (hij : j.val = i.val + 1) (B : ℝ)
    {T : Set ℂ} (hT : T ∈ codiscrete ℂ) {U : Set (Fin r → ℂ)} (hU : IsOpen U) (hdU : Dense U) :
    ∃ ν ∈ kpEisensteinConvergenceSet l, ∀ᶠ η in 𝓝 ν,
      η ∈ kpEisensteinConvergenceSet l ∧ B < (gap n i j η).re ∧ gap n i j η ∈ T ∧ η ∈ U := by
  let C := kpEisensteinConvergenceSet l ∩ {ν | B < (gap n i j ν).re}
  have hg : Continuous (gap n i j) := by fun_prop
  have hC : IsOpen C := (isOpen_kpEisensteinConvergenceSet l).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hg))
  obtain ⟨y, hy, hlarge⟩ :=
    exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l (max B 0)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hyC : y ∈ C := by
    refine ⟨hy, ?_⟩
    change B < (gap n i j y).re
    simp only [gap, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.sub_re]
    exact ((le_max_left B 0).trans_lt (hlarge i j hij)).trans_le
      (le_mul_of_one_le_left ((le_max_right B 0).trans_lt (hlarge i j hij)).le hn)
  have hne : i ≠ j := by intro e; subst j; omega
  obtain ⟨x, hxT, hxC⟩ := (dense_gap_preimage (n := n) hne hT).exists_mem_open hC ⟨y, hyC⟩
  have hoT : IsOpen ((gap n i j) ⁻¹' T) := (mem_codiscrete'.mp hT).1.preimage hg
  obtain ⟨ν, hνU, hν⟩ := hdU.exists_mem_open (hC.inter hoT) ⟨x, hxC, hxT⟩
  refine ⟨ν, hν.1.1, ?_⟩
  filter_upwards [(hC.inter hoT).mem_nhds hν, hU.mem_nhds hνU] with η hη hηU
  exact ⟨hη.1.1, hη.1.2, hη.2, hηU⟩

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ} {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {ω ω' : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  {χ : Fin r → Fin r → HeckeCharacter K}

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Z" => kpPowerCenterPreimage D c
local notation "T" => kpAdelicTorusPreimage D
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "Hs" H:arg => kpAdelicLocalProduct D H
local notation "Q" H:arg => kpStarQuotient D c σ H
local notation "hB[" h "]" => le_trans h (kpAdelicTorusPreimage_le_borelPreimage D)
local notation "avg[" H "," h "," ξ "," m "]" => kpSectionAverage p (Hs H) S₀ hB[h] ξ m

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance (L : Subgroup E) : MeasurableSpace (L ⧸ (S₀).subgroupOf L) := borel _

variable
  (ψ : UnitaryAdditiveCharacter (Adeles K))
  (ψf : ∀ v : FinitePlace K,
    @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology)
  (μf : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

include hOpen hπ hA hσ in
/-- Compare the conjugate star average of an adjacent normalized flat value with a
holomorphic selected-place value multiplied by the selected Hecke epsilon factor. -/
def KPNormalizedFlatAdjacentStarSelectedStatement : Prop :=
  have := ‹Finite A›;
  (∀ x : K, ψ (diagonal K x) = 1) →
  (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) →
  (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
  (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
  KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε →
  IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  (∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
  (∀ i j, i ≠ j → χ j i = (χ i j)⁻¹) →
  ∀ (i j : Fin r), j.val = i.val + 1 →
  let w := Equiv.swap i j
  ∀ (H H' : ∀ v, Subgroup (D.localCocycle v).Extension),
    IsKPLocalMaximalAbelianFamily D H → IsKPLocalMaximalAbelianFamily D H' →
    Hs H' = (Hs H).map (MulAut.conj (σ (GroupScheme.GeneralLinear.permGL K w))).toMonoidHom →
    ∀ (hc : Z ≤ Hs H) (hc' : Z ≤ Hs H') (hT : Hs H ≤ T) (hT' : Hs H' ≤ T)
      (ξ : Hs H →* ℂˣ) (ξ' : Hs H' →* ℂˣ),
      IsKPStarCharacter D c σ (Hs H) hc ω ξ → IsKPStarCharacter D c σ (Hs H') hc' ω' ξ' →
      (∀ (h : Hs H) (h' : Hs H'),
        (h' : E) = σ (GroupScheme.GeneralLinear.permGL K w) * h *
          (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ → ξ' h' = ξ h) →
      ∀ (m : Measure (Q H)) (m' : Measure (Q H')),
        IsProbabilityMeasure m → IsProbabilityMeasure m' →
        SMulInvariantMeasure (Hs H) (Q H) m → SMulInvariantMeasure (Hs H') (Q H') m' →
        CompactSpace (Q H) → CompactSpace (Q H') →
      ∀ f ∈ Γ ω,
        (∀ z ∈ strip n l, kpNormalizedFlatSection D N w (flatBorelFamily p f) z ∈ Γ ω') →
      ∀ (S : Finset (FinitePlace K)),
        (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 ∧
          (topologicalData v).multiplicativeConductor ((χ i j).finiteComponent v) = 0) →
      ∀ (dR dR' : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
        (dC dC' : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData),
        (∀ v, IsRealCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dR v)) →
        (∀ v, IsRealCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dR' v)) →
        (∀ v, IsComplexCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dC v)) →
        (∀ v, IsComplexCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dC' v)) →
      ∀ (g : E) (B : ℝ) (J L : V → ℂ), DifferentiableOn ℂ L (strip n l) →
        let b : ℂ := kpSelectedPlaceCovolume K
        let Q₀ := kpSphericalComplementDenominator (χ i j) dR dC S
        let E₀ := kpSelectedHeckeEpsilon ψf μf aR aC (χ i j) S dR dC
        (∀ z ∈ kpEisensteinConvergenceSet l, B < (gap n i j z).re →
          borelIntertwiningIntegral U μ w (flatBorelFamily p (avg[H, hT, ξ, m] f) z) g =
            b⁻¹ * kpPartialSphericalFactor (χ i j) S (gap n i j z) * J z ∧
          L z = (Q₀ (gap n i j z) / Q₀ (gap n i j z + 1)) * J z) →
        ∀ z ∈ strip n l,
          flatBorelFamily p (avg[H', hT', ξ', m']
            (kpNormalizedFlatSection D N w (flatBorelFamily p f) z)) (kpWeylParameter w z) g =
          (b⁻¹ * E₀ (gap n i j z)) * L z

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)

set_option maxHeartbeats 1500000 in
include hN hμ in
/-- Continue the selected-place comparison from a right subchamber to the strip. -/
theorem IsKPNormalizedIntertwiningFamily.flatValue_kpSectionAverage_adjacent_selected :
    KPNormalizedFlatAdjacentStarSelectedStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ε := ε) (μ := μ) (N := N)
      (ω := ω) (ω' := ω') (l := l) (χ := χ) ψ ψf μf aR aC := by
  intro hdiag hψf hψR hψC hFact hω hl hχ hχinv i j hij w H H' hH hH' hconj
    hc hc' hT hT' ξ ξ' hξ hξ' htransport m m' hm hm' hmInv hm'Inv hQ hQ' f hf hsec
    S hS dR dR' dC dC' hdR hdR' hdC hdC' g B J L hL b Q₀ E₀ hmatch
  let : IsProbabilityMeasure m := hm
  have hij' : i < j := Fin.lt_def.mpr (by omega)
  obtain ⟨Λ, Λ', B₁, hΛ, hΛ', hFE, hP⟩ := kpHeckeSelectedCompletion ψf μf aR aC ψ
    hdiag hψf hψR hψC (χ i j) S _ ((hχ i j hij'.ne).norm_onIdeles hl hij'.ne) hS
    dR dR' dC dC' hdR hdR' hdC hdC'
  let z := gap n i j
  let Λs (k m : Fin r) := if (k, m) = (i, j) then Λ else if (k, m) = (j, i) then Λ'
    else Classical.choose (HeckeCharacter.exists_isCompletedLFunction (χ k m))
  have hΛs k m (_ : k ≠ m) : (χ k m).IsCompletedLFunction (Λs k m) := by
    dsimp [Λs]
    split_ifs with he he'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hΛ
    · obtain ⟨hk, hm⟩ := Prod.mk.inj he'
      subst k
      subst m
      rw [hχinv i j hij'.ne]
      exact hΛ'
    · exact Classical.choose_spec (HeckeCharacter.exists_isCompletedLFunction (χ k m))
  have hΛsi : Λs i j = Λ := by simp [Λs]
  have hΛsj : Λs j i = Λ' := by simp [Λs, hij'.ne.symm]
  have hInv : permutationInversions r w = {(i, j)} := permutationInversions_adjacentSwap hij.symm
  let av := avg[H, hT, ξ, m] f
  let I (ν : V) := borelIntertwiningIntegral U μ w (flatBorelFamily p av ν) g
  let F (ν : V) := (b⁻¹ * E₀ (z ν)) * L ν
  have hz : Differentiable ℂ z := by dsimp [z, gap]; fun_prop
  have hE₀ := (differentiable_kpSelectedHeckeEpsilon ψf μf aR aC (χ i j) S dR dC).comp hz
  have hF : DifferentiableOn ℂ F (strip n l) := (hE₀.differentiableOn.const_mul b⁻¹).mul hL
  have hint : kpEisensteinConvergenceSet l ⊆ kpFlatIntertwiningAbsoluteConvergenceSet
      D hOpen hπ hA σ hσ μ av w g := fun ν hν =>
    kpSectionAverageFlatIntertwining D c hOpen hπ hA σ hσ H hT ε
      hQ hH hc ω ξ l hξ hω hl m inferInstance μ hμ f hf ν hν w g
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have hheight : Differentiable ℂ (fun ν : V => borelHeightCharacter (kpWeylParameter w ν) t) :=
    (differentiable_borelHeightCharacter t).comp
      (differentiable_pi.2 fun k => differentiable_apply (w⁻¹ k))
  have hI : DifferentiableOn ℂ I (kpEisensteinConvergenceSet l) := by
    refine (hheight.differentiableOn.mul
      (differentiableOn_kpNormalizedIntertwining_flatBorelFamily_of_integrable D hOpen hπ
        hA σ hσ μ av w g hint)).congr fun ν _ => ?_
    exact borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ
      μ w (flatBorelFamily p av ν) ν ht
  obtain ⟨ν₀, hν₀, hnear⟩ := exists_eventually_adjacent_chamber (n := n) l hij (max B B₁)
    hFE (isOpen_kpIntertwiningNormalizationRegular n Λs) (dense_kpIntertwiningNormalizationRegular n hΛs)
  have hminus (ν : V) : 1 + n * (ν j - ν i) = 1 - z ν := by dsimp [z, gap]; ring
  have hlocal : ∀ᶠ ν in 𝓝 ν₀,
      Λ (1 + z ν) * I ν = Λ' (1 - z ν) * F ν := by
    filter_upwards [hnear] with ν hν
    obtain ⟨hν, hB, he, _⟩ := hν
    obtain ⟨hi, hJ⟩ := hmatch ν hν ((le_max_left _ _).trans_lt hB)
    change I ν = b⁻¹ * kpPartialSphericalFactor (χ i j) S (z ν) * J ν at hi
    change Λ (z ν) = E₀ (z ν) * Λ' (1 - z ν) at he
    rw [add_comm 1 (z ν), hi]
    calc
      _ = b⁻¹ * (Λ (z ν + 1) * kpPartialSphericalFactor (χ i j) S (z ν)) * J ν := by ring
      _ = _ := by
        rw [hP (z ν) ((le_max_right _ _).trans_lt hB), he]
        dsimp only [F]
        change L ν = (Q₀ (z ν) / Q₀ (z ν + 1)) * J ν at hJ
        rw [hJ]
        ring
  let Λt (k m : Fin r) := Λs m k
  have hΛm (q) (hq : q ∈ permutationInversions r w) : MeromorphicOn (Λs q.1 q.2) univ :=
    (hΛs _ _ ((mem_permutationInversions_iff r w q).mp hq).1.ne).1
  have hΛtm (q) (hq : q ∈ permutationInversions r w) : MeromorphicOn (Λt q.1 q.2) univ :=
    (hΛs _ _ ((mem_permutationInversions_iff r w q).mp hq).1.ne.symm).1
  obtain ⟨G, hG, hGmatch⟩ := kpNormalizedFlatChamberGluing n l w Λs Λt I F hΛm hΛtm hI hF
    ⟨ν₀, hν₀, hlocal.mono fun ν hv => by simpa [hInv, hΛsi, Λt, hΛsj, z] using hv⟩
  have hGreg (ν : V) (hν : ν ∈ kpEisensteinConvergenceSet l)
      (hr : IsKPIntertwiningNormalizationRegular n Λs ν) :
      Λ (1 + z ν) * I ν = Λ' (1 - z ν) * G ν := by
    have hreg (q) (hq : q ∈ permutationInversions r w) :
        AnalyticAt ℂ (Λs q.1 q.2) (1 + n * (ν q.1 - ν q.2)) ∧
          AnalyticAt ℂ (Λt q.1 q.2) (1 - n * (ν q.1 - ν q.2)) := by
      rw [hInv, Finset.mem_singleton] at hq
      subst q
      exact ⟨(hr i j hij'.ne).1, hminus ν ▸ (hr j i hij'.ne.symm).1⟩
    simpa [hInv, hΛsi, Λt, hΛsj, z] using hGmatch ν hν hreg
  have hGnear : G =ᶠ[𝓝 ν₀] F := by
    filter_upwards [hlocal, hnear] with ν hν hnr
    have he := hGreg ν hnr.1 hnr.2.2.2
    have hne := (hnr.2.2.2 j i hij'.ne.symm).2
    rw [hΛsj, hminus] at hne
    exact mul_left_cancel₀ hne (he.symm.trans hν)
  have hGan := analyticOnNhd_of_differentiableOn (isOpen_strip n l) hG
  have hFG : Set.EqOn G F (strip n l) := hGan.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_of_differentiableOn (isOpen_strip n l) hF)
    (convex_strip n l).isPreconnected (mem_strip_of_dominant n hν₀) hGnear
  intro ν hν
  calc
    _ = G ν := (hN.flatValue_kpSectionAverage_weyl hμ hω hl hχ hχinv hΛs hFact w H H' hH hH' hconj
      hc hc' hT hT' ξ ξ' hξ hξ' htransport m m' hm hm' hmInv hm'Inv hQ' f hf hsec g G hG
      (fun η hη hr => by
        have he := hGreg η hη hr
        have hne := (hr j i hij'.ne.symm).2
        rw [hΛsj, hminus] at hne
        rw [kpIntertwiningNormalizationFactor, hInv, Finset.prod_singleton, hΛsi, hΛsj, hminus]
        change G η = Λ (1 + z η) / Λ' (1 - z η) * I η
        apply mul_left_cancel₀ hne
        rw [← he]
        field_simp) ν hν).symm
    _ = F ν := hFG hν

end Langlands.KazhdanPatterson
