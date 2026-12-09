import Langlands.Covering.CentralCoverStandardSlabEstimate
import Langlands.Global.AdelicLocalFinitenessResidualOperators

/-! # Weighted chamber estimate on a finite central covering -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped BigOperators CategoryTheory.MonObj Classical ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel LeftCosetSpace

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  (j : CoverStandardRadicalLifts 𝓕 π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "Δ" => simpleRelativeRoots 𝓕.i 𝓕.ν
local notation "V[" J "]" => adelicPoints F G (standardUnipotent 𝓕.i 𝓕.ν (Subtype.val J))
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "D̃" => π ⁻¹' fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p₀)
local notation "mW[" W "]" => coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ W

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom 𝓕.i 𝓕.ν ∅) K)
  [Fintype (simpleRelativeRoots 𝓕.i 𝓕.ν)] [DecidableEq (simpleRelativeRoots 𝓕.i 𝓕.ν)] {r : ℕ}
  (e : RealCharacterDual F (Standard.parabolicScheme 𝓕.i 𝓕.ν ∅) ≃L[ℝ]
    ((simpleRelativeRoots 𝓕.i 𝓕.ν → ℝ) × (Fin r → ℝ)))

local notation "coords" => (chamberCoords hK e ∘ π)
local notation "roots[" J "]" => (fun β : Δ => Subtype.val β ∈ Subtype.val (J : Idx))
local notation "Dir[" J "]" => ({β : Δ // ¬ roots[J] β} ⊕ Fin r)

include hπ in
private theorem measurable_orthantHeight_cover (τ : Δ → ℝ) (J : Idx) (ε : Fin r → Bool)
    (k : Dir[J]) : Measurable (orthantHeight coords τ roots[J] ε k) := by
  have hc := (continuous_chamberCoords hK e).measurable.comp hπ.isCoveringMap.continuous.measurable
  rcases k with β | l
  · exact (((measurable_pi_apply β.1).comp measurable_fst).comp hc).sub_const _
  · refine Measurable.add_const ?_ _
    have hm : Measurable (fun x : E => (coords x).2 l) :=
      ((measurable_pi_apply l).comp measurable_snd).comp hc
    by_cases hε : ε l
    · simp only [orthantCoord, hε, ↓reduceIte]
      exact hm
    · simp only [orthantCoord, hε, Bool.false_eq_true, ↓reduceIte]
      exact hm.neg

private theorem isLiftedLeviNormalizingPoint_orthantShift (a : Δ → E) (z : Fin r → E) (J : Idx)
    (haN : ∀ β : Δ, ¬ roots[J] β → IsLiftedLeviNormalizingPoint (π := π) J (a β))
    (hzN : ∀ l, IsLiftedLeviNormalizingPoint (π := π) J (z l))
    (ε : Fin r → Bool) (k : Dir[J]) :
    IsLiftedLeviNormalizingPoint (π := π) J (orthantShift a z roots[J] ε k) := by
  rcases k with β | l
  · exact haN β.1 β.2
  · simp only [orthantShift, Sum.elim_inr]
    split_ifs
    · exact hzN l
    · refine ⟨?_, fun x hx => ((hzN l).2 x hx).inv_left⟩
      rw [map_inv]
      exact (hzN l).1.inv

include hσ in
private theorem exists_coverOrthantSlabEstimate (a : Δ → E) (z : Fin r → E)
    (hca : ∀ β x, coords (a β * x) = coords x + (Pi.single β 1, 0))
    (hcz : ∀ l x, coords (z l * x) = coords x + (0, Pi.single l 1))
    (J : Idx)
    (haN : ∀ β : Δ, ¬ roots[J] β → IsLiftedLeviNormalizingPoint (π := π) J (a β))
    (hzN : ∀ l, IsLiftedLeviNormalizingPoint (π := π) J (z l))
    (τ : Δ → ℝ) (ε : Fin r → Bool) (M : ℝ) :
    ∃ R₀ : ℝ, ∀ (ra : Δ → ℝ) (rb : Fin r → ℝ),
      (∀ β, R₀ ≤ ra β) → (∀ l, R₀ ≤ rb l) →
    ∀ (m : Dir[J] → ℕ) (p : ∀ k, Fin (m k) → ℂ), (∀ k, ∑ q, ‖p k q‖ ≤ M) →
    let μW := mW[orthantWeight (chamberCoords hK e) ra rb τ roots[J] ε]
    let μbox := μW.restrict (orthantBox coords τ roots[J] ε m)
    let μpos := μW.restrict (orthantPos coords τ roots[J] ε)
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {φ : E → ℂ}, Measurable φ →
      (∀ h ∈ j.coverCosetSubgroup J, ∀ x, φ (h * x) = φ x) →
      MemLp φ 2 μbox →
      (∀ k, MemLp (coverResidualFun (orthantShift a z roots[J] ε k) (p k) φ) 2 μpos) →
      MemLp φ 2 μpos ∧
      lpNorm φ 2 μpos ≤ C * (lpNorm φ 2 μbox +
        ∑ k, lpNorm (coverResidualFun (orthantShift a z roots[J] ε k) (p k) φ) 2 μpos) := by
  classical
  let c := chamberCoords hK e
  let b := orthantShift a z roots[J] ε
  have hb (k) := isLiftedLeviNormalizingPoint_orthantShift a z J haN hzN ε k
  let : LocallyCompactSpace V[J] :=
    (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν J.1).locallyCompactSpace
  let d (k : Dir[J]) : ℝ≥0 := mulEquivHaarChar (conjPoints F G (π (b k)) (hb k).1.2.1 (hb k).1.2.2)
  choose R hR using fun k => exists_rate_factor_gt (d k) (mulEquivHaarChar_pos _) M
  refine ⟨∑ k, |R k|, fun ra rb hra hrb m p hcoef => ?_⟩
  have hRk (k : Dir[J]) : R k ≤ ∑ k, |R k| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun l _ => abs_nonneg (R l)) (Finset.mem_univ k))
  have hrate (k : Dir[J]) : R k ≤ orthantRate ra rb roots[J] k := by
    rcases k with β | l
    · exact (hRk _).trans (hra β.1)
    · exact (hRk _).trans (hrb l)
  let κ (k : Dir[J]) : ℝ≥0 := (Real.exp (2 * orthantRate ra rb roots[J] k)).toNNReal
  have hκ (k) : 0 < κ k := Real.toNNReal_pos.mpr (Real.exp_pos _)
  let W := orthantWeight c ra rb τ roots[J] ε
  have hWm : Measurable W := by
    have hw : Measurable fun v : (Δ → ℝ) × (Fin r → ℝ) =>
        ENNReal.ofReal (Real.exp (-2 * orthantLogWeight ra rb ε v)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (continuous_orthantLogWeight ra rb ε).measurable))
    exact (hw.indicator (measurableSet_leviRegion τ roots[J])).comp (continuous_chamberCoords hK e).measurable
  have hcH {l : A} (hl : l ∈ cosetSubgroup F G 𝓕.i 𝓕.ν J.1) (x : A) : c (l * x) = c x :=
    chamberCoords_cosetSubgroup_mul hK 𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic e J.2 hl x
  have hWH : ∀ l ∈ cosetSubgroup F G 𝓕.i 𝓕.ν J.1, ∀ x, W (l * x) = W x := fun l hl x => by
    simp only [W, orthantWeight, hcH hl x]
  have hW : ∀ k x, W x = κ k * W (π (b k) * x) := by
    intro k x
    obtain ⟨y, rfl⟩ := hπ.surjective x
    rw [← map_mul]
    exact orthantWeight_shift coords a z hca hcz ra rb τ roots[J] ε k y
  have htH : ∀ k, ∀ l ∈ j.coverCosetSubgroup J, ∀ x,
      orthantHeight coords τ roots[J] ε k (l * x) = orthantHeight coords τ roots[J] ε k x := by
    intro k l hl x
    have hcoords : coords (l * x) = coords x := by
      simpa only [Function.comp_apply, map_mul] using hcH (j.coverCosetSubgroup_le_comap hσ J hl) (π x)
    cases k <;> simp only [orthantHeight, Sum.elim_inl, Sum.elim_inr, hcoords]
  have hsmall : ∀ k, ∑ q, ‖p k q‖ * (NNReal.sqrt (κ k * d k) : ℝ) ^ (q : ℕ) <
      (NNReal.sqrt (κ k * d k) : ℝ) ^ m k := by
    intro k
    obtain ⟨h1, hM⟩ := hR k _ (hrate k)
    exact lowerMass_lt_pow (p k) h1 ((hcoef k).trans_lt hM)
  exact j.coverStandardSlabEstimate hπ hσ J Dir[J] b hb W hWm hWH κ hκ hW
    (orthantHeight coords τ roots[J] ε) (measurable_orthantHeight_cover hπ hK e τ J ε)
    htH (orthantHeight_shift coords a z hca hcz τ roots[J] ε) m p hsmall

/-- Uniformly for bounded lower coefficients, sufficiently large weight rates
give the weighted chamber bound by box and residual norms on the covering. -/
def CoverChamberEmbeddingStatement : Prop :=
  IsRationalLift π σ →
    ∀ (a : Δ → E) (z : Fin r → E),
      (∀ β x, coords (a β * x) = coords x + (Pi.single β 1, 0)) →
      (∀ l x, coords (z l * x) = coords x + (0, Pi.single l 1)) →
    ∀ (P : Type w) [Fintype P] (J : P → Idx),
      (∀ p β, ¬ roots[J p] β → IsLiftedLeviNormalizingPoint (π := π) (J p) (a β)) →
      (∀ p l, IsLiftedLeviNormalizingPoint (π := π) (J p) (z l)) →
    ∀ (τ : Δ → ℝ) (M : ℝ),
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ (ra : Δ → ℝ) (rb : Fin r → ℝ),
      (∀ β, R₀ ≤ ra β) → (∀ l, R₀ ≤ rb l) →
    ∀ (m : ∀ (p : P), (Fin r → Bool) → Dir[J p] → ℕ)
      (coef : ∀ p ε k, Fin (m p ε k) → ℂ), (∀ p ε k, ∑ q, ‖coef p ε k q‖ ≤ M) →
    let μW := mW[siegelWeight (chamberCoords hK e) ra rb τ]
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℂ) (φ : P → E → ℂ),
      Measurable f → (∀ p, Measurable (φ p)) →
      (∀ p, ∀ h ∈ j.coverCosetSubgroup (J p), ∀ x, φ p (h * x) = φ p x) →
      f =ᵐ[μW] (fun x => ∑ p, φ p x) →
      (∀ p ε, MemLp (φ p) 2 (μW.restrict (orthantBox coords τ roots[J p] ε (m p ε)))) →
      (∀ p ε k, MemLp (coverResidualFun (orthantShift a z roots[J p] ε k) (coef p ε k) (φ p)) 2
        (μW.restrict (orthantPos coords τ roots[J p] ε))) →
      MemLp f 2 μW ∧ lpNorm f 2 μW ≤ C * ∑ p, ∑ ε : Fin r → Bool,
        (lpNorm (φ p) 2 (μW.restrict (orthantBox coords τ roots[J p] ε (m p ε))) +
          ∑ k, lpNorm (coverResidualFun (orthantShift a z roots[J p] ε k) (coef p ε k) (φ p)) 2
            (μW.restrict (orthantPos coords τ roots[J p] ε)))

set_option maxHeartbeats 950000 in
theorem coverChamberEmbedding : j.CoverChamberEmbeddingStatement.{u, v, w} hπ hK e := by
  classical
  intro hσ a z hca hcz P _ J haN hzN τ M
  let ν₀ := (coverHaarMeasure hπ).restrict D̃
  have hcm := (continuous_chamberCoords hK e).measurable.comp hπ.isCoveringMap.continuous.measurable
  have hR (p : P) (ε : Fin r → Bool) :=
    j.exists_coverOrthantSlabEstimate hπ hσ hK e a z hca hcz (J p) (haN p) (hzN p) τ ε M
  choose R hRest using hR
  have hR₀ : 0 ≤ ∑ p, ∑ ε, |R p ε| := by positivity
  refine ⟨∑ p, ∑ ε, |R p ε|, hR₀, fun ra rb hra hrb m coef hcoef => ?_⟩
  have hRle (p : P) (ε : Fin r → Bool) : R p ε ≤ ∑ p, ∑ ε, |R p ε| :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun ε => |R p ε|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ ε)).trans
      (Finset.single_le_sum (f := fun p => ∑ ε, |R p ε|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))
  have hest (p : P) (ε : Fin r → Bool) := hRest p ε ra rb (fun β => (hRle p ε).trans (hra β))
    (fun l => (hRle p ε).trans (hrb l)) (m p ε) (coef p ε) (hcoef p ε)
  choose Cpe hCpe1 hCpe using hest
  let Ctot := ∑ p, ∑ ε, Cpe p ε
  have hCpe0 (p : P) (ε) : 0 ≤ Cpe p ε := zero_le_one.trans (hCpe1 p ε)
  have hCpe_le (p : P) (ε : Fin r → Bool) : Cpe p ε ≤ Ctot :=
    (Finset.single_le_sum (f := fun ε => Cpe p ε)
      (fun ε _ => hCpe0 p ε) (Finset.mem_univ ε)).trans
      (Finset.single_le_sum (f := fun p => ∑ ε, Cpe p ε)
        (fun p _ => Finset.sum_nonneg fun ε _ => hCpe0 p ε) (Finset.mem_univ p))
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun ε _ => hCpe0 p ε
  have hrb0 : ∀ l, 0 ≤ rb l := fun l => hR₀.trans (hrb l)
  let K₀ := Real.exp (2 * ∑ l, rb l)
  have hK₀ : 0 ≤ K₀ := (Real.exp_pos _).le
  refine ⟨K₀ * Ctot, mul_nonneg hK₀ hCtot0, fun f φ hf hφm hφH hdec hbox hres => ?_⟩
  let μW := ν₀.withDensity (siegelWeight coords ra rb τ)
  change f =ᵐ[μW] (fun x => ∑ p, φ p x) at hdec
  let box p ε := orthantBox coords τ roots[J p] ε (m p ε)
  let pos p ε := orthantPos coords τ roots[J p] ε
  let residual p ε k := coverResidualFun (orthantShift a z roots[J p] ε k) (coef p ε k) (φ p)
  have hboxm (p : P) (ε : Fin r → Bool) : MeasurableSet (box p ε) := by
    have h (k : Dir[J p]) := measurable_orthantHeight_cover hπ hK e τ (J p) ε k
    change MeasurableSet {x | ∀ k, 0 < orthantHeight coords τ roots[J p] ε k x ∧
      orthantHeight coords τ roots[J p] ε k x ≤ m p ε k}
    have hs : {x | ∀ k, 0 < orthantHeight coords τ roots[J p] ε k x ∧
        orthantHeight coords τ roots[J p] ε k x ≤ m p ε k} =
      ⋂ k, ({x | 0 < orthantHeight coords τ roots[J p] ε k x} ∩
        {x | orthantHeight coords τ roots[J p] ε k x ≤ m p ε k}) := by ext x; simp
    rw [hs]
    exact MeasurableSet.iInter fun k =>
      (measurableSet_lt measurable_const (h k)).inter (measurableSet_le (h k) measurable_const)
  have hboxsub (p : P) (ε : Fin r → Bool) : box p ε ⊆ pos p ε := fun _ hx k => (hx k).1
  have hP (p : P) := siegel_estimate_of_orthants ν₀ hcm ra rb hrb0 τ roots[J p]
    (fun ε => box p ε) (hboxm p) (hboxsub p) (Cpe p) (hCpe0 p) (hφm p) (residual p)
    (fun ε hb hr => hCpe p ε (hφm p) (hφH p) hb hr) (hbox p) (hres p)
  choose hmemP hboundP using hP
  have hsum : MemLp (fun x => ∑ p, φ p x) 2 μW := by
    have hs := memLp_finsetSum' Finset.univ fun p _ => hmemP p
    convert hs using 1
    funext x
    simp [Finset.sum_apply]
  refine ⟨hsum.ae_eq hdec.symm, ?_⟩
  have hnorm : lpNorm f 2 μW ≤ ∑ p, lpNorm (φ p) 2 μW := by
    unfold lpNorm
    rw [eLpNorm_congr_ae hdec, ← ENNReal.toReal_sum fun p _ => (hmemP p).eLpNorm_ne_top]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun p _ => (hmemP p).eLpNorm_ne_top) ?_
    have hs := eLpNorm_sum_le («μ» := μW) (p := 2) (s := Finset.univ) (f := φ) (by norm_num)
    convert hs using 2
    funext x
    simp [Finset.sum_apply]
  let normSum p ε := lpNorm (φ p) 2 (μW.restrict (box p ε)) +
    ∑ k, lpNorm (residual p ε k) 2 (μW.restrict (pos p ε))
  have hterm (p : P) : lpNorm (φ p) 2 μW ≤ (K₀ * Ctot) * ∑ ε, normSum p ε := by
    refine (hboundP p).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK₀
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ε _ => ?_
    exact mul_le_mul_of_nonneg_right (hCpe_le p ε)
      (add_nonneg lpNorm_nonneg (Finset.sum_nonneg fun _ _ => lpNorm_nonneg))
  refine hnorm.trans ?_
  change ∑ p, lpNorm (φ p) 2 μW ≤ K₀ * Ctot * ∑ p, ∑ ε, normSum p ε
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => hterm p

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
