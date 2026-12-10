import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy
import Langlands.Covering.KazhdanPatterson.KPCompletedRootQuotient
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Global.EisensteinGenericInjectivity.MeromorphicDet
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Level-uniform continuation of scalar KP Euler products -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped Classical Manifold NNReal Topology

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.Meromorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.EisensteinGenericInjectivity (isMeromorphicOn_prod)
open HeckeFunctionalEquation LocalFactor.Archimedean IsDedekindDomain

universe u

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

private abbrev PositiveRoots (r : ℕ) := {q : Fin r × Fin r // q.1 < q.2}

set_option hygiene false in
local notation "V" => (Fin r → ℂ)
set_option hygiene false in
local notation "I" w => (permutationInversions r w)
set_option hygiene false in
local notation "P" => (PositiveRoots r)

private abbrev gap (n : ℕ) (q : Fin r × Fin r) (ν : V) : ℂ := n * (ν q.1 - ν q.2)

private theorem inversion_lt {w : Equiv.Perm (Fin r)} (p : I(w)) :
    p.val.1 < p.val.2 :=
  ((mem_permutationInversions_iff r w p.val).mp p.property).1

private def rootMap (n : ℕ) (q : Fin r × Fin r) : V →L[ℂ] ℂ :=
  let ev (i : Fin r) : V →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
  (n : ℂ) • (ev q.1 - ev q.2)

private theorem rootMap_apply (n : ℕ) (q : Fin r × Fin r) (ν : V) :
    rootMap n q ν = gap n q ν := rfl

private theorem rootMap_surjective (n : ℕ) [NeZero n] {q : Fin r × Fin r}
    (hq : q.1 < q.2) : Function.Surjective (rootMap n q) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  intro z
  let ν : V := Pi.single q.1 (z / n)
  refine ⟨ν, ?_⟩
  rw [rootMap_apply]
  change (n : ℂ) * (ν q.1 - ν q.2) = z
  simp [ν, hq.ne.symm, mul_div_cancel₀ _ hn]

/-- Parameters whose scaled positive root differences avoid the prescribed exceptional sets. -/
def kpScaledPositiveRootComplement (n : ℕ) (Z : P → Set ℂ) : Set V :=
  {ν | ∀ q : P, gap n q.val ν ∉ Z q}

private theorem rootComplement_open_dense (n : ℕ) [NeZero n] (Z : P → Set ℂ)
    (hZ : ∀ q, IsClosed (Z q) ∧ IsNowhereDense (Z q)) :
    IsOpen (kpScaledPositiveRootComplement n Z) ∧
      Dense (kpScaledPositiveRootComplement n Z) := by
  have he : kpScaledPositiveRootComplement n Z = ⋂ q : P, rootMap n q.val ⁻¹' (Z q)ᶜ := by
    ext ν
    simp only [kpScaledPositiveRootComplement, mem_ofPred_eq, mem_iInter, mem_preimage,
      mem_compl_iff, rootMap_apply]
  have ho (q : P) := (hZ q).1.isOpen_compl.preimage (rootMap n q.val).continuous
  have hd (q : P) : Dense (Z q)ᶜ :=
    (isClosed_isNowhereDense_iff_compl.mp (hZ q)).2
  rw [he]
  exact ⟨isOpen_iInter_of_finite ho,
    dense_iInter_of_isOpen ho fun q => (hd q).preimage
      ((rootMap n q.val).isOpenMap (rootMap_surjective n q.2))⟩

private theorem isMeromorphicOn_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] ℂ) (hL : Function.Surjective L)
    {Q : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hdU : Dense U)
    (hQ : Meromorphic Q) (ha : AnalyticOnNhd ℂ Q U) :
    IsMeromorphicOn 𝓘(ℂ, E) (Q ∘ L) (L ⁻¹' U) := by
  rw [isMeromorphicOn_iff]
  refine ⟨hU.preimage L.continuous, hdU.preimage (L.isOpenMap hL),
    ha.differentiableOn.comp L.differentiable.differentiableOn (mapsTo_preimage _ _), ?_⟩
  intro x
  obtain ⟨m, hm⟩ := hQ (L x)
  let g (y : E) := (L y - L x) ^ m
  let h (y : E) := g y * Q (L y)
  have hh : AnalyticAt ℂ h x := by
    simpa only [h, g, smul_eq_mul, Function.comp_def] using hm.comp (L.analyticAt x)
  obtain ⟨δ, hδ, hball⟩ := hh.exists_ball_analyticOnNhd
  let W := Metric.ball x δ
  have hxW : x ∈ W := Metric.mem_ball_self hδ
  have hWo : IsOpen W := Metric.isOpen_ball
  have hnonempty : (L '' W).Nonempty := ⟨L x, mem_image_of_mem L hxW⟩
  obtain ⟨z, hz, hzne⟩ := (dense_compl_singleton (L x)).exists_mem_open
    (L.isOpenMap hL W hWo) hnonempty
  obtain ⟨y, hy, rfl⟩ := hzne
  exact ⟨W, hWo, (convex_ball x δ).isConnected ⟨x, hxW⟩, hxW, g, h,
    (L.differentiable.sub_const (L x)).differentiableOn.pow m,
    ⟨y, hy, pow_ne_zero m (sub_ne_zero.mpr hz)⟩, hball.differentiableOn, fun _ _ => rfl⟩

private abbrev rightChamber (n : ℕ) (l : Fin r → ℝ) (w : Equiv.Perm (Fin r)) (B : ℝ) :
    Set V :=
  {ν | ν ∈ kpEisensteinConvergenceSet l ∧ ∀ p : I(w), B < (gap n p.val ν).re}

private theorem rightChamber_open_nonempty (n : ℕ) [NeZero n] (l : Fin r → ℝ)
    (w : Equiv.Perm (Fin r)) (B : ℝ) :
    IsOpen (rightChamber n l w B) ∧ (rightChamber n l w B).Nonempty := by
  constructor
  · have he : rightChamber n l w B = kpEisensteinConvergenceSet l ∩
        ⋂ p : I(w), {ν | B < (gap n p.val ν).re} := by
      ext ν
      simp
    rw [he]
    exact (isOpen_kpEisensteinConvergenceSet l).inter
      (isOpen_iInter_of_finite fun p => isOpen_lt continuous_const (by fun_prop))
  · obtain ⟨ν, hν, hreg⟩ :=
      exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l (max B 0)
    have hdiff : ∀ (d : ℕ) (i j : Fin r), j.val = i.val + d + 1 →
        max B 0 < (ν i).re - (ν j).re := by
      intro d
      induction d with
      | zero =>
        intro i j hij
        exact hreg i j (by omega)
      | succ d ih =>
        intro i j hij
        let k : Fin r := ⟨i.val + 1, by omega⟩
        have h₁ := hreg i k rfl
        have h₂ := ih k j (by dsimp [k]; omega)
        linarith [le_max_right B 0]
    refine ⟨ν, hν, fun p => ?_⟩
    have hp := Fin.lt_def.mp (inversion_lt p)
    have h := hdiff (p.val.2.val - p.val.1.val - 1) p.val.1 p.val.2 (by omega)
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have hpos : 0 < (ν p.val.1).re - (ν p.val.2).re := (le_max_right B 0).trans_lt h
    simp only [gap, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.sub_re]
    exact ((le_max_left B 0).trans_lt h).trans_le (le_mul_of_one_le_left hpos.le hn)

/-- A selected-place integral has an entire numerator after multiplication by the
reciprocal local factors at the selected finite and all infinite places. -/
def HasKPSelectedSphericalEntireContinuation (n : ℕ) (l : Fin r → ℝ)
    (w : Equiv.Perm (Fin r)) (χ : Fin r → Fin r → HeckeCharacter K)
    (S : Finset (FinitePlace K)) (Jsel : V → ℂ) : Prop :=
  ∀ (dR : ↥(I(w)) → {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : ↥(I(w)) → {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData),
    (∀ p v, IsRealCharacterPresentation v.2 ((χ p.val.1 p.val.2).infiniteComponent v.1)
      (dR p v)) →
    (∀ p v, IsComplexCharacterPresentation v.2 ((χ p.val.1 p.val.2).infiniteComponent v.1)
      (dC p v)) →
    ∃ (B : ℝ) (H : V → ℂ), Differentiable ℂ H ∧
      ∀ ν ∈ rightChamber n l w B,
        H ν = (∏ p : I(w), kpSphericalComplementDenominator (χ p.val.1 p.val.2)
          (dR p) (dC p) S (gap n p.val ν)) * Jsel ν

/-- A fixed family of Hecke characters gives one closed nowhere dense exceptional set
per positive root for Euler-factored scalar intertwining integrals. These sets work for
all permutations, all selected finite sets and all entire selected-place numerators. -/
def KPUniformSphericalContinuationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r n : ℕ) [NeZero n]
    (l : Fin r → ℝ) (χ : Fin r → Fin r → HeckeCharacter K) (Λ : Fin r → Fin r → ℂ → ℂ),
    (∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    (∀ i j, i < j → ∀ x : Ideles K,
      ‖((χ i j).onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^
        ((n : ℝ) * (l i - l j))) →
    ∃ Z : P → Set ℂ, (∀ q, IsClosed (Z q) ∧ IsNowhereDense (Z q)) ∧
      ∀ (w : Equiv.Perm (Fin r)) (S : Finset (FinitePlace K)) (J Jsel : V → ℂ) (B : ℝ),
        DifferentiableOn ℂ J (kpEisensteinConvergenceSet l) →
        (∀ ν ∈ rightChamber n l w B,
          J ν = (∏ p : I(w), kpPartialSphericalFactor (χ p.val.1 p.val.2) S
            (gap n p.val ν)) * Jsel ν) →
        HasKPSelectedSphericalEntireContinuation n l w χ S Jsel →
        ∃ T : V → ℂ, IsMeromorphicOn 𝓘(ℂ, V) T (kpScaledPositiveRootComplement n Z) ∧
          EqOn T J (kpEisensteinConvergenceSet l)

theorem kpUniformSphericalContinuation : KPUniformSphericalContinuationStatement.{u} := by
  intro K _ _ r n _ l χ Λ hΛ hχ
  have hcom (q : P) := kpCompletedRootQuotient K (χ q.val.1 q.val.2)
    (Λ q.val.1 q.val.2) ((n : ℝ) * (l q.val.1 - l q.val.2))
    (hΛ _ _ q.property) (hχ _ _ q.property)
  choose dR dC Z Bq Q hdR hdC hZc hZd hQ hcomp using hcom
  have hZ (q : P) := And.intro (hZc q) (hZd q)
  refine ⟨Z, hZ, ?_⟩
  let U := kpScaledPositiveRootComplement n Z
  obtain ⟨hUo, hUd⟩ := rootComplement_open_dense n Z hZ
  intro w S J Jsel B hJ hfactor hsel
  let q (p : I(w)) : P := ⟨p.val, inversion_lt p⟩
  obtain ⟨Bsel, H, hH, hHeq⟩ := hsel (dR ∘ q) (dC ∘ q)
    (fun p v => hdR (q p) v) (fun p v => hdC (q p) v)
  let T : V → ℂ := H * ∏ p : I(w), fun ν => Q (q p) S (gap n p.val ν)
  have hQprod : IsMeromorphicOn 𝓘(ℂ, V)
      (∏ p : I(w), fun ν => Q (q p) S (gap n p.val ν)) U := by
    apply isMeromorphicOn_prod Finset.univ hUo hUd
    intro p _
    have hp := isMeromorphicOn_pullback (rootMap n p.val) (rootMap_surjective n (inversion_lt p))
      (hZc (q p)).isOpen_compl ((isClosed_isNowhereDense_iff_compl.mp (hZ (q p))).2)
      (hQ (q p) S).1 (hQ (q p) S).2
    exact hp.restrict_domain hUo hUd (fun ν hν => hν (q p))
  have hHmer : IsMeromorphicOn 𝓘(ℂ, V) H univ := by
    rw [isMeromorphicOn_iff]
    exact ⟨isOpen_univ, dense_univ, hH.differentiableOn, fun x =>
      ⟨univ, isOpen_univ, isConnected_univ, mem_univ x, fun _ => 1, H,
        differentiableOn_const 1, ⟨x, mem_univ x, one_ne_zero⟩, hH.differentiableOn,
        fun ν _ => one_mul (H ν)⟩⟩
  have hT : IsMeromorphicOn 𝓘(ℂ, V) T U := by
    simpa only [univ_inter] using hHmer.mul hQprod
  let B₀ := max (max B Bsel) (∑ p : I(w), |Bq (q p)|)
  have hB (p : I(w)) : Bq (q p) ≤ B₀ :=
    ((le_abs_self _).trans (Finset.single_le_sum (fun p _ => abs_nonneg (Bq (q p)))
      (Finset.mem_univ p))).trans (le_max_right _ _)
  obtain ⟨hVo, hVne⟩ := rightChamber_open_nonempty n l w B₀
  have hST : ∀ ν ∈ kpEisensteinConvergenceSet l, ν ∈ U → J ν = T ν := by
    refine eqOn_of_differentiableOn_of_isMeromorphicOn hJ (isOpen_kpEisensteinConvergenceSet l)
      (convex_kpEisensteinConvergenceSet l).isPreconnected hT hVo hVne (fun _ hν => hν.1) ?_
    intro ν hν _
    have h₁ : ν ∈ rightChamber n l w B := ⟨hν.1, fun p =>
      ((le_max_left B Bsel).trans (le_max_left _ _)).trans_lt (hν.2 p)⟩
    have h₂ : ν ∈ rightChamber n l w Bsel := ⟨hν.1, fun p =>
      ((le_max_right B Bsel).trans (le_max_left _ _)).trans_lt (hν.2 p)⟩
    rw [hfactor ν h₁]
    simp only [T, Pi.mul_apply, Finset.prod_apply]
    rw [hHeq ν h₂]
    have hprod :
        (∏ p : I(w), kpPartialSphericalFactor (χ p.val.1 p.val.2) S (gap n p.val ν)) =
          (∏ p : I(w), kpSphericalComplementDenominator (χ p.val.1 p.val.2)
            (dR (q p)) (dC (q p)) S (gap n p.val ν)) *
          ∏ p : I(w), Q (q p) S (gap n p.val ν) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ =>
        hcomp (q p) S (gap n p.val ν) ((hB p).trans_lt (hν.2 p))
    rw [hprod]
    simp only [Function.comp_apply]
    ring
  refine ⟨(kpEisensteinConvergenceSet l).piecewise J T, hT.congr_domain ?_, ?_⟩
  · intro ν hν
    by_cases h : ν ∈ kpEisensteinConvergenceSet l
    · rw [piecewise_eq_of_mem _ _ _ h, hST ν h hν]
    · exact piecewise_eq_of_notMem _ _ _ h
  · intro ν hν
    exact piecewise_eq_of_mem _ _ _ hν

end Langlands.KazhdanPatterson
