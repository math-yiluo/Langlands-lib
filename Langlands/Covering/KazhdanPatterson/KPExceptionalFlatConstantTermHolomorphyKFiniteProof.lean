import Langlands.Covering.KazhdanPatterson.KPExceptionalFlatConstantTermHolomorphyKFinite
import Langlands.Covering.KazhdanPatterson.KPExceptionalFlatConstantTermHolomorphyReduction
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstanceProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningHolomorphyProof

/-! # The Weyl sum for the normalized compact-finite flat constant term -/

noncomputable section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped Manifold NNReal

universe u w

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear NumberField
open Langlands.Analysis.Meromorphic KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)

/-- A common domain for the scalar evaluations of a finite meromorphic expansion.
For an empty expansion use the whole parameter space. -/
private theorem exists_meromorphic_sum_domain {r k : ℕ} {E : Type*}
    (ψ : Fin k → E → ℂ) {a : Fin k → (Fin r → ℂ) → ℂ} {U : Set (Fin r → ℂ)}
    (ha : ∀ i, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (a i) U) :
    ∃ V : Set (Fin r → ℂ), ∀ g : E,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => ∑ i, a i ν * ψ i g) V := by
  cases k with
  | zero =>
    refine ⟨univ, fun g => ?_⟩
    simpa using (isMeromorphicOn_const (E := Fin r → ℂ) 0)
  | succ k =>
    exact ⟨U, fun g => isMeromorphicOn_sum Finset.univ (ha 0).1 (ha 0).2.1
      (fun i _ => (ha i).mul_const (ψ i g))⟩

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

/-- The Weyl sum argument uses continuation and normalized holomorphy only for the
chosen section. Compact finiteness is preserved as a hypothesis on this section. -/
theorem kpExceptionalFlatConstantTermHolomorphyKFiniteProperties_of_normalizedIntertwining [Finite A]
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
    (hNorm : KPNormalizedIntertwiningHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε)
    (hCont : ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      let S := {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
        IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
      ∀ (w : Equiv.Perm (Fin r)), ∀ f ∈ S,
        ∃ (M : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (U : Set (Fin r → ℂ)),
          (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) U) ∧
          letI := D.adelicTopology
          IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D)
            (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w)
            w f M) :
    KPExceptionalFlatConstantTermHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε := by
  intro ω l hω hl hexc χ hχ Λ hΛ C hC hCν S f hf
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
    (isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ hω hl hf.1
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
      hμ hω hl hf.1 hF hs g).2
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

/-- Apply the compact-finite intertwining continuation with the Weyl conjugate character. -/
theorem kpExceptionalFlatConstantTermHolomorphyKFinite_of_normalization
    (hNorm : KPNormalizedIntertwiningHolomorphyKFiniteStatement.{u}) :
    KPExceptionalFlatConstantTermHolomorphyKFiniteStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  obtain ⟨μ, hμ⟩ : ∃ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ :=
    ⟨adeleCovolumeHaar K, isCovolumeOneAdeleHaar_adeleCovolumeHaar K⟩
  refine kpExceptionalFlatConstantTermHolomorphyKFiniteProperties_of_normalizedIntertwining _ c hOpen hπ
    _ _ _ ε μ hμ (hNorm K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) ?_
  intro ω l hω hl S w f hf
  obtain ⟨-, hI, -, -⟩ := kpCoverEisensteinInstance K n hζ r c hc ρ J hJ s hs hcoeff hTor
    hOpen hπ ε μ hε hμ
  obtain ⟨k, ψ, a, U, -, ha, hcont⟩ := hI ω l hω hl w _
    ((isConjugateCharacter_iff_kpEisensteinWeylCharacter _ c _
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff
        hTor) w ω _).mpr rfl) f hf.1 hf.2
  obtain ⟨V, hV⟩ := exists_meromorphic_sum_domain ψ ha
  exact ⟨_, V, hV, hcont⟩

/-- The normalized flat Borel constant term is holomorphic near the exceptional
parameter for sections finite under the archimedean compact subgroup. -/
theorem kpExceptionalFlatConstantTermHolomorphyKFinite :
    KPExceptionalFlatConstantTermHolomorphyKFiniteStatement.{u} :=
  kpExceptionalFlatConstantTermHolomorphyKFinite_of_normalization
    kpNormalizedIntertwiningHolomorphyKFinite

end Langlands.KazhdanPatterson
