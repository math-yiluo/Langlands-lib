import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardAdjacentIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity
import Langlands.Representation.Archimedean.RealPairLFactorRegularityProof

/-! Holomorphy of a real adjacent standard-model exchange from its two-block presentation. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear BlockShape Langlands.Archimedean Langlands.LocalFactor.Archimedean LeviTensor
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

set_option backward.isDefEq.respectTransparency false

namespace AdjacentIntegral

variable {N : ℕ} {B : BlockShape N} {i j : Fin B.length}

private theorem differentiable_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℂ) (hf : ∀ l, Differentiable ℂ (f l)) :
    Differentiable ℂ fun t => ∏ l, f l t := by
  classical
  intro t
  exact (HasFDerivAt.finsetProd (g' := fun l => fderiv ℂ (f l) t)
    fun l _ => (hf l t).hasFDerivAt).differentiableAt

private theorem differentiable_pairEntries : Differentiable ℂ
    (pairEntries i j : (Fin B.length → ℂ) → Fin 2 → ℂ) := by
  apply differentiable_pi.mpr
  intro l
  fin_cases l
  · exact differentiable_apply i
  · exact differentiable_apply j

private theorem differentiable_principalSeriesCharacter (x : Fin B.length → RealBlock)
    (hx : ∀ l, (x l).rank = B.size l) (d : Fin N → ℝˣ) :
    Differentiable ℂ (fun t : Fin B.length → ℂ => principalSeriesCharacter ℝ N
      (realPositionCharacter (realTwistedList x t)) d) := by
  unfold principalSeriesCharacter
  apply differentiable_product
  intro l
  apply Differentiable.mul_const
  let ia := B.indexEquiv.symm l
  have hl : B.indexEquiv ia = l := B.indexEquiv.apply_symm_apply l
  have he (t : Fin B.length → ℂ) : realPositionCharacter (realTwistedList x t) l (d l) =
      realPositionCharacter [x ia.1] ia.2 (d l) *
        ((‖(d l : ℝ)‖ ^ Module.finrank ℝ ℝ : ℝ) : ℂ) ^ t ia.1 := by
    simpa only [hl] using realPositionCharacter_twistedList x t hx ia.1 ia.2 (d l)
  simp_rw [he]
  have hd : ((‖(d l : ℝ)‖ ^ Module.finrank ℝ ℝ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.mpr (d l).ne_zero)
  exact Differentiable.const_mul ((differentiable_apply ia.1).const_cpow (.inl hd)) _

private theorem differentiable_inv_inducingCharacter (m : B.Levi ℝ) :
    Differentiable ℂ (fun t : Fin B.length → ℂ => (inducingCharacter B t m)⁻¹) := by
  apply Differentiable.inv
  · unfold inducingCharacter
    apply differentiable_product
    intro l
    exact ((differentiable_apply l).add_const _).const_cpow (.inl (Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (normalizedDeterminantAbs ℝ _ (m l)).ne_zero)))
  · exact fun t => PrincipalSeries.inducingCharacter_ne_zero t m

local notation "σ" => Equiv.swap i j
local notation "Q" => pairShape B (i := i) (j := j)
local notation "σ₂" => Equiv.swap (0 : Fin 2) 1
local notation "r" => B.size i + B.size j
local notation "π[" x "]" => realStandardSingletonBlocks B x
local notation "π₂[" x "]" => realStandardSingletonBlocks Q (pairEntries i j x)

private theorem chartNumerator_one {n : ℕ} {C D : BlockShape n} {π : Blocks ℝ C} {π' : Blocks ℝ D}
    {θ' : (Fin C.length → ℂ) → Fin D.length → ℂ}
    (P : MeromorphicFamily π π' id θ') (t : Fin C.length → ℂ) (f : inducedKFinite π t)
    (k : unitaryCompact ℝ n) :
    P.chartNumerator t (compactRestriction f) k 1 = ((P.num t).val f).val k.val := by
  have h := congrFun (congrFun (P.chart t f) k) 1
  simpa [compactRestriction, slice, inducingCharacter] using h.symm

private theorem num_eq_den_mul_integral {n : ℕ} {C : BlockShape n} (π : Blocks ℝ C)
    (τ : Equiv.Perm (Fin C.length)) (μ : AdditiveHaarMeasure ℝ)
    (U : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ)) (t : Fin C.length → ℂ)
    (hU : U.IsRegularAt t) (hI : IsIntertwiningIntegral μ τ π t (U.value t))
    (f : inducedKFinite π t) (g : Langlands.GeneralLinear n ℝ) :
    ((U.num t).val f).val g = U.den t * (∫ y : InversionCoordinates C τ → ℝ,
      f.val (inversionIntegralArgument (B := C) τ y g) ∂(Measure.pi fun _ => μ.measure)) := by
  unfold inversionIntegralArgument
  rw [(hI f g).2]
  change ((U.num t).val f).val g = U.den t * ((U.den t)⁻¹ * ((U.num t).val f).val g)
  rw [← mul_assoc, mul_inv_cancel₀ hU, one_mul]

set_option maxHeartbeats 1500000 in
/-- A regular normalized presentation for the two selected real standard blocks gives a
regular normalized presentation for their adjacent exchange in the ambient shape. -/
theorem normalizedHolomorphicAt_of_pair (hij : i.val + 1 = j.val)
    (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ)
    (x : Fin B.length → RealBlock) (hx : ∀ l, (x l).rank = B.size l)
    (hπ : ∀ l, ((π[x]) l).IsIrreducibleAdmissible)
    (hxParam : IsBlockParameters realParameterSystem (π[x]) (fun l => [x l]))
    (s : Fin B.length → ℂ)
    (hpair : IsNormalizedHolomorphicAt realParameterSystem a σ₂ (π₂[x]) (pairEntries i j s)) :
    IsNormalizedHolomorphicAt realParameterSystem a σ (π[x]) s := by
  let S := realParameterSystem
  let μ := S.selfDualMeasure a
  let q := pairEntries i j (A := ℂ)
  obtain ⟨P, ⟨pars₂, V, hpars₂, hV, hnorm₂⟩, hP⟩ := hpair
  obtain ⟨U, hU⟩ := hex μ N B (π[x]) hπ σ
  obtain ⟨c, hc⟩ := id hU
  obtain ⟨c₂, hc₂⟩ := hV
  have hij_ne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  let pars (l : Fin B.length) : List S.Param :=
    if l = i then pars₂ 0 else if l = j then pars₂ 1 else [x l]
  have hpars : IsBlockParameters S (π[x]) pars := by
    intro l
    by_cases hi : l = i
    · subst l
      simpa [pars, realStandardSingletonBlocks] using hpars₂ 0
    · by_cases hj : l = j
      · subst l
        simpa [pars, hi, realStandardSingletonBlocks] using hpars₂ 1
      · simpa only [pars, ite_eq_right hi, ite_eq_right hj] using hxParam l
  have hinv := permutationInversions_adjacent B hij
  have hinv₂ : permutationInversions 2 σ₂ = {(0, 1)} :=
    permutationInversions_adjacent Q (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl
  let n₁ := normalizingNumerator S σ pars
  let n₂ := normalizingDenominator S σ pars a
  have hn₁ (t) : n₁ t = normalizingNumerator S σ₂ pars₂ (q t) := by
    simp [n₁, normalizingNumerator, hinv, hinv₂, pars, hij_ne.symm, q]
  have hn₂ (t) : n₂ t = normalizingDenominator S σ₂ pars₂ a (q t) := by
    simp [n₂, normalizingDenominator, hinv, hinv₂, pars, hij_ne.symm, q]
  let C₀ : Set (Fin B.length → ℂ) := {t | max c c₂ < (t i - t j).re}
  let C := C₀ ∩ {t | n₁ t ≠ 0}
  have hC₀ : IsOpen C₀ := isOpen_lt continuous_const
    (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  have hC₀ne : C₀.Nonempty := by
    refine ⟨fun l => if l = i then ((max c c₂ + 1 : ℝ) : ℂ) else 0, ?_⟩
    simp [C₀, hij_ne.symm]
    constructor <;> linarith [le_max_left c c₂, le_max_right c c₂]
  have hn₁d : Differentiable ℂ n₁ := normalizingNumerator_differentiable σ pars
  have hn₁ne : ∃ t, n₁ t ≠ 0 :=
    exists_normalizingNumerator_ne_zero (S := S)
      (fun xs ys z h => realPairLFactorRightHalfPlaneRegularity xs ys z h) σ pars
  have hC : IsOpen C := hC₀.inter (isOpen_ne_fun hn₁d.continuous continuous_const)
  have hCne : C.Nonempty := (dense_ne_zero_of_differentiable hn₁d hn₁ne).inter_open_nonempty C₀ hC₀ hC₀ne
  have hright (t) (ht : t ∈ C) := hc t (by
    rw [hinv]
    intro ij h
    obtain rfl := Finset.mem_singleton.mp h
    exact (le_max_left _ _).trans_lt ht.1)
  have hright₂ (t) (ht : t ∈ C) := hc₂ (q t) (by
    rw [hinv₂]
    intro ij h
    obtain rfl := Finset.mem_singleton.mp h
    exact (le_max_right _ _).trans_lt ht.1)
  have hqd : Differentiable ℂ q := differentiable_pairEntries
  let D := P.den ∘ q
  let b (t : Fin B.length → ℂ) := (D t * n₂ t) / (n₁ t * U.den t)
  apply normalizedHolomorphicAt_of_compactChartContinuation hpars hU
    (fun l => (hπ (σ⁻¹ l)).2) (realPairEpsilon_differentiable a)
    hC hCne (P.den_differentiable.comp hqd) hP (b := b)
  swap
  · intro t ht
    have hU₀ : U.den t ≠ 0 := (hright t ht).1
    have hn : n₁ t ≠ 0 := ht.2
    change (n₁ t * U.den t) * b t = D t * n₂ t
    dsimp only [b]
    rw [mul_comm, div_mul_cancel₀ _ (mul_ne_zero hn hU₀)]
  intro f k m
  let B' := permutedShape B σ
  let x' (l : Fin B'.length) := x (σ⁻¹ l)
  have hx' (l) : (x' l).rank = B'.size l := hx (σ⁻¹ l)
  obtain ⟨d, v, κ, hκ, hmk⟩ := PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact
    (B'.leviEmbedding ℝ m * k.val)
  let k₀ : unitaryCompact ℝ N := ⟨κ, hκ⟩
  let f₂ := pairSlice hij x hx 0 k₀ f
  let L (t : Fin B.length → ℂ) := P.chartNumerator (q t) (compactRestriction f₂) 1 1
  let ψ (t : Fin B.length → ℂ) := principalSeriesCharacter ℝ N
    (realPositionCharacter (realTwistedList x' (permutedParameter σ t))) d
  let γ (t : Fin B.length → ℂ) := (inducingCharacter B' (permutedParameter σ t) m)⁻¹
  have hσd : Differentiable ℂ (permutedParameter σ : (Fin B.length → ℂ) → Fin B'.length → ℂ) :=
    differentiable_pi.mpr fun l => differentiable_apply (σ⁻¹ l)
  refine ⟨fun t => γ t * ψ t * L t, ?_, ?_⟩
  · exact (((differentiable_inv_inducingCharacter m).comp hσd).mul
      ((differentiable_principalSeriesCharacter x' hx' d).comp hσd)).mul
      ((P.chartNumerator_differentiable (compactRestriction f₂) 1 1).comp hqd)
  intro t ht
  let ft := changeExponents B (π[x]) 0 t f
  let ft₂ := pairSlice hij x hx t k₀ ft
  let w := (U.num t).val ft
  have hw : w.val ∈ kFiniteFunctions
      (realStandardModule N (realTwistedList x' (permutedParameter σ t))) (unitaryCompact ℝ N) := by
    rw [← inducedKFinite_realStandardSingletonBlocks x' hx']
    exact w.2
  have hwChart : U.chartNumerator t (compactRestriction f) k m = γ t * ψ t * w.val κ := by
    rw [← compactRestriction_changeExponents B (π[x]) 0 t f]
    change U.chartNumerator t (compactRestriction ft) k m = _
    calc
      _ = compactRestriction w k m := congrFun (congrFun (U.chart t ft).symm k) m
      _ = _ := by
        change γ t * w.val (B'.leviEmbedding ℝ m * k.val) = _
        rw [hmk, hw.1.1.2 d v κ, mul_assoc]
  rw [hwChart]
  change γ t * ψ t * L t = _
  suffices h : L t = b t * w.val κ by rw [h]; ring
  have hf₂ : compactRestriction ft₂ = compactRestriction f₂ := by
    dsimp only [ft₂, ft, f₂]
    rw [pairSlice_changeExponents hij x hx, compactRestriction_changeExponents]
  have hL : L t = ((P.num (q t)).val ft₂).val 1 := by
    change P.chartNumerator (q t) (compactRestriction f₂) 1 1 = _
    rw [← hf₂, chartNumerator_one P (q t) ft₂]
    rfl
  let I₁ := ∫ y : InversionCoordinates B σ → ℝ,
    ft.val (inversionIntegralArgument (B := B) σ y κ) ∂(Measure.pi fun _ => μ.measure)
  let I₂ := ∫ y : InversionCoordinates Q σ₂ → ℝ,
    ft₂.val (inversionIntegralArgument (B := Q) σ₂ y 1) ∂(Measure.pi fun _ => μ.measure)
  have hI : I₁ = I₂ := integral_eq_pairSlice hij μ.measure x hx t k₀ ft
  have hwval : w.val κ = U.den t * I₁ :=
    num_eq_den_mul_integral (π[x]) σ μ U t (hright t ht).1 (hright t ht).2 ft κ
  have hVval : ((V.num (q t)).val ft₂).val 1 = V.den (q t) * I₂ :=
    num_eq_den_mul_integral (π₂[x]) σ₂ μ V (q t) (hright₂ t ht).1 (hright₂ t ht).2 ft₂ 1
  have hrel := congrArg (fun M : InducedMap (π₂[x]) (q t) (permutedBlocks σ₂ (π₂[x]))
    (permutedParameter σ₂ (q t)) => (M.val ft₂).val 1) (hnorm₂ (q t))
  change (normalizingNumerator S σ₂ pars₂ (q t) * V.den (q t)) * ((P.num (q t)).val ft₂).val 1 =
    (D t * normalizingDenominator S σ₂ pars₂ a (q t)) * ((V.num (q t)).val ft₂).val 1 at hrel
  rw [← hn₁ t, ← hn₂ t, ← hL, hVval, ← hI] at hrel
  have hV₀ : V.den (q t) ≠ 0 := (hright₂ t ht).1
  have hnum : n₁ t * L t = D t * n₂ t * I₁ := by
    apply mul_right_cancel₀ hV₀
    linear_combination hrel
  have hU₀ : U.den t ≠ 0 := (hright t ht).1
  have hn : n₁ t ≠ 0 := ht.2
  have hL' : L t = (D t * n₂ t * I₁) / n₁ t := (eq_div_iff hn).2 (by rw [mul_comm]; exact hnum)
  rw [hL', hwval]
  dsimp only [b]
  field_simp [hn, hU₀]

end AdjacentIntegral

private theorem standard_parameter (y : RealBlock) (hy : IsRealUnitaryDiscreteBlock y) :
    IsRealLanglandsParameter (realStandardBlock y.rank [y]) [y] := by
  apply isRealLanglandsParameter_realStandardBlock_singleton
  intro d hd
  subst y
  exact hy.2

private theorem standard_isTempered (y : RealBlock) (hy : IsRealUnitaryDiscreteBlock y) :
    IsTemperedBlock realParameterSystem (realStandardBlock y.rank [y]) := by
  refine ⟨[y], standard_parameter y hy, ?_⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact hy.1

private def pairHolomorphicAt {n : ℕ} (a : ℝˣ) (C : BlockShape n) (hc : C.length = 2)
    (z : Fin 2 → RealBlock) (t : Fin 2 → ℂ) : Prop :=
  IsNormalizedHolomorphicAt realParameterSystem a
    (Equiv.swap ((finCongr hc).symm 0) ((finCongr hc).symm 1))
    (realStandardSingletonBlocks C (z ∘ finCongr hc)) (t ∘ finCongr hc)

private theorem pairHolomorphicAt_congr {n : ℕ} {a : ℝˣ} {C D : BlockShape n}
    {hc : C.length = 2} {hd : D.length = 2} {z : Fin 2 → RealBlock} {t : Fin 2 → ℂ}
    (h : C = D) : pairHolomorphicAt a D hd z t → pairHolomorphicAt a C hc z t := by
  subst D
  exact id

private theorem pairHolomorphicAt_discrete
    (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (y z : RealBlock) (hy : y.rank = m) (hz : z.rank = n)
    (hdy : IsRealUnitaryDiscreteBlock y) (hdz : IsRealUnitaryDiscreteBlock z)
    (t : Fin 2 → ℂ) (ht : 0 ≤ (t 0 - t 1).re) :
    pairHolomorphicAt a (Shahidi.twoBlocks m n hm hn) rfl ![y, z] t := by
  subst m
  subst n
  cases y with
  | character c =>
    cases z with
    | character d =>
      have hEq : Shahidi.twoBlocks 1 1 hm hn = singletons 2 :=
        BlockShape.ext_of_size rfl fun l => by fin_cases l <;> rfl
      apply pairHolomorphicAt_congr hEq (hd := rfl)
      apply realSingletonAdjacentHolomorphy a 2 _ _ 0 1 (by decide) t ht
      intro l
      fin_cases l
      · exact ⟨isIrreducibleAdmissible_realStandardBlock_singleton (.character c),
          standard_isTempered (.character c) hdy⟩
      · exact ⟨isIrreducibleAdmissible_realStandardBlock_singleton (.character d),
          standard_isTempered (.character d) hdz⟩
    | induced d =>
      have hEq : Shahidi.twoBlocks 1 2 hm hn = RealMixedPair.shape false :=
        BlockShape.ext_of_size rfl fun l => by fin_cases l <;> rfl
      apply pairHolomorphicAt_congr hEq (hd := rfl)
      apply RealMixedPair.normalizedHolomorphicAt hex a false c d hdz.2 t
      have hc : c.exponent.re = 0 := hdy.1
      have hd : d.exponent.re = 0 := hdz.1
      simpa [RealMixedPair.relativeExponent, Complex.add_re, Complex.sub_re, hc, hd] using ht
  | induced d =>
    cases z with
    | character c =>
      have hEq : Shahidi.twoBlocks 2 1 hm hn = RealMixedPair.shape true :=
        BlockShape.ext_of_size rfl fun l => by fin_cases l <;> rfl
      apply pairHolomorphicAt_congr hEq (hd := rfl)
      apply RealMixedPair.normalizedHolomorphicAt hex a true c d hdy.2 t
      have hc : c.exponent.re = 0 := hdz.1
      have hd : d.exponent.re = 0 := hdy.1
      simpa [RealMixedPair.relativeExponent, Complex.add_re, Complex.sub_re, hc, hd] using ht
    | induced e =>
      have hEq : Shahidi.twoBlocks 2 2 hm hn = realInducedPairShape :=
        BlockShape.ext_of_size rfl fun l => by fin_cases l <;> rfl
      apply pairHolomorphicAt_congr hEq (hd := rfl)
      apply realInducedPairBlocks_normalizedHolomorphicAt hex a d e hdy.2 hdz.2 t
      have hd : d.exponent.re = 0 := hdy.1
      have he : e.exponent.re = 0 := hdz.1
      simpa [Complex.add_re, Complex.sub_re, hd, he] using ht

/-- Adjacent normalized exchanges of canonical real discrete-series blocks are holomorphic
on the closed half-plane of the exchanged pair. -/
def RealStandardAdjacentHolomorphy : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (x : Fin B.length → RealBlock),
    (∀ l, (x l).rank = B.size l) → (∀ l, IsRealUnitaryDiscreteBlock (x l)) →
    ∀ (i j : Fin B.length), i.val + 1 = j.val →
      ∀ s : Fin B.length → ℂ, 0 ≤ (s i - s j).re →
        IsNormalizedHolomorphicAt realParameterSystem a (Equiv.swap i j)
          (realStandardSingletonBlocks B x) s

/-- The two-block rank-one, mixed and rank-two results yield adjacent holomorphy in
arbitrary real standard-model induction. -/
theorem realStandardAdjacentHolomorphy (hex : UnnormalizedPresentationExistenceFor ℝ) :
    RealStandardAdjacentHolomorphy := by
  intro a N B x hx hdisc i j hij s hs
  have hadm (l : Fin B.length) : ((realStandardSingletonBlocks B x) l).IsIrreducibleAdmissible := by
    unfold realStandardSingletonBlocks
    rw [← hx l]
    exact isIrreducibleAdmissible_realStandardBlock_singleton (x l)
  have hpars : IsBlockParameters realParameterSystem (realStandardSingletonBlocks B x)
      (fun l => [x l]) := by
    intro l
    change IsRealLanglandsParameter (realStandardBlock (B.size l) [x l]) [x l]
    rw [← hx l]
    exact standard_parameter (x l) (hdisc l)
  apply AdjacentIntegral.normalizedHolomorphicAt_of_pair hij hex a x hx hadm hpars s
  exact pairHolomorphicAt_discrete hex a (B.positive i) (B.positive j) (x i) (x j)
    (hx i) (hx j) (hdisc i) (hdisc j) (AdjacentIntegral.pairEntries i j s) hs

end Langlands.NormalizedIntertwining.Archimedean
