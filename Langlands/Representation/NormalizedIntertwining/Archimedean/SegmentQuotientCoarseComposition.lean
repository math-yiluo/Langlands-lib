import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwiningProof

/-! # The fine operator precomposed with a segment quotient embedding -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean LeviTensor Stages
open private segmentQuotientInputs_of_strict from
  Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwiningProof
open private comparisonFor_of_integralComparison from
  Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwiningFromIntegral
open private realLanglandsParameter_perm_of_discreteSeries from
  Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwiningProof

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

section Embeddings

variable {N : ℕ} {B C : BlockShape N} {π : Blocks F B} {ρ : Blocks F C}
  {τ : Equiv.Perm (Fin B.length)} {σ : Equiv.Perm (Fin C.length)} {a : Fˣ}
  {p : (Fin B.length → ℂ) → Fin C.length → ℂ}

private def postcomposeEmbedding
    (P : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks τ π) i).gkRep)
    (E : ∀ t, InducedMap (permutedBlocks τ π) (permutedParameter τ t)
      (permutedBlocks σ ρ) (permutedParameter σ (p t)))
    (e : CompactChart F (permutedShape B τ) →ₗ[ℂ] CompactChart F (permutedShape C σ))
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (u : (Fin B.length → ℂ) → ℂ) (hu : Differentiable ℂ u) :
    MeromorphicFamily π (permutedBlocks σ ρ) id (fun t => permutedParameter σ (p t)) := by
  let r : inducedKFinite π 0 →ₗ[ℂ] CompactChart F B := compactRestriction
  have hl := r.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (compactRestriction_injective (π := π) 0))
  let L := hl.choose
  have hL : L.comp r = LinearMap.id := hl.choose_spec
  refine {
    den := P.den
    den_differentiable := P.den_differentiable
    den_ne_zero := P.den_ne_zero
    num t := u t • HarishChandraPair.coefficientIntertwinersComp (P.num t) (E t)
    chartNumerator t := u t • (e.comp (P.chartNumerator t)).comp (r.comp L)
    chartNumerator_differentiable := ?_
    chart := ?_ }
  · intro φ k m
    change Differentiable ℂ (fun t => u t * e (P.chartNumerator t (r (L φ))) k m)
    let l : CompactChart F (permutedShape C σ) →ₗ[ℂ] ℂ :=
      { toFun := fun g => g k m
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact hu.mul (P.differentiable_linear_chartNumerator hadm e l (L φ))
  · intro t f
    have hfixed : r (L (compactRestriction f)) = compactRestriction f := by
      let f₀ := changeExponents B π t 0 f
      have hf₀ : r f₀ = compactRestriction f := compactRestriction_changeExponents B π t 0 f
      rw [← hf₀]
      exact congrArg r (LinearMap.congr_fun hL f₀)
    change compactRestriction (u t • (E t).1 ((P.num t).1 f)) =
      u t • e (P.chartNumerator t (r (L (compactRestriction f))))
    rw [map_smul, he, P.chart, hfixed]

set_option maxHeartbeats 1300000 in
private theorem exists_precomposition_of_coarse
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (E₁ : ∀ t, InducedMap π t ρ (p t))
    (E₂ : ∀ t, InducedMap (permutedBlocks τ π) (permutedParameter τ t)
      (permutedBlocks σ ρ) (permutedParameter σ (p t)))
    (e₁ : CompactChart F B →ₗ[ℂ] CompactChart F C)
    (e₂ : CompactChart F (permutedShape B τ) →ₗ[ℂ] CompactChart F (permutedShape C σ))
    (hE₁ : ∀ t f, compactRestriction ((E₁ t).1 f) = e₁ (compactRestriction f))
    (hE₂ : ∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f))
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks τ π) i).gkRep)
    (hnum : ∀ ds, ∃ t, normalizingNumerator S τ ds t ≠ 0)
    (hU : ∀ U', IsUnnormalizedPresentation (S.selfDualMeasure a) σ ρ U' →
      ∃ U, IsUnnormalizedPresentation (S.selfDualMeasure a) τ π U ∧
        (∀ t, U.den t = U'.den (p t)) ∧
        ∀ t f, (E₂ t).1 ((U.num t).1 f) = (U'.num (p t)).1 ((E₁ t).1 f))
    (hsc : ∀ ds es, IsBlockParameters S π ds → IsBlockParameters S ρ es →
      ∃ u : (Fin B.length → ℂ) → ℂ, Differentiable ℂ u ∧ (∀ t, u t ≠ 0) ∧
        (∀ t, normalizingNumerator S τ ds t = normalizingNumerator S σ es (p t)) ∧
        ∀ t, normalizingDenominator S σ es a (p t) = u t * normalizingDenominator S τ ds a t)
    (P : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (hP : IsNormalizedPresentation S a τ π P)
    (G : MeromorphicFamily ρ (permutedBlocks σ ρ) p (fun t => permutedParameter σ (p t)))
    (hG : IsRestrictedPresentation (IsNormalizedPresentation S a σ ρ) p G) :
    ∃ (Q : MeromorphicFamily π (permutedBlocks σ ρ) id (fun t => permutedParameter σ (p t)))
      (u : (Fin B.length → ℂ) → ℂ),
      Q.den = P.den ∧ (∀ t, u t ≠ 0) ∧
      (∀ t f, (Q.num t).1 f = u t • (E₂ t).1 ((P.num t).1 f)) ∧
      ∀ t f, G.den t • (Q.num t).1 f = Q.den t • (G.num t).1 ((E₁ t).1 f) := by
  obtain ⟨P₀, ⟨es, U', hes, hU', hP₀⟩, hp, hd, hPG⟩ := hG
  obtain ⟨ds, V, hds, hV, hPV⟩ := hP
  obtain ⟨U, hU₀, hden, hcomm⟩ := hU U' hU'
  obtain ⟨u, hdu, hu, hN, hD⟩ := hsc ds es hds hes
  have hPU := normalization_cleared_eq_of_unnormalized hε hV hU₀ hPV
  let d (t : Fin B.length → ℂ) := normalizingNumerator S τ ds t * U.den t
  let b := normalizingDenominator S τ ds a
  let Q := postcomposeEmbedding P hadm E₂ e₂ hE₂ u hdu
  let T := G.precompose_chart E₁ e₁ hE₁
  have hd' : Differentiable ℂ d := (normalizingNumerator_differentiable τ ds).mul U.den_differentiable
  have hdne : ∃ t, d t ≠ 0 := by
    obtain ⟨t, htu, htn⟩ := (dense_ne_zero_of_differentiable U.den_differentiable U.den_ne_zero).exists_mem_open
      (isOpen_ne_fun (normalizingNumerator_differentiable τ ds).continuous continuous_const) (hnum ds)
    exact ⟨t, mul_ne_zero htn htu⟩
  let W := {t | d t ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun hd'.continuous continuous_const
  have hne : ({t | P₀.den (p t) ≠ 0} ∩ W).Nonempty := hd.exists_mem_open hW hdne
  have hopen : IsOpen ({t | P₀.den (p t) ≠ 0} ∩ W) :=
    (isOpen_ne_fun (P₀.den_differentiable.continuous.comp hp) continuous_const).inter hW
  have hcross := Q.weighted_num_eq_of_nonempty_open T G.den_differentiable P.den_differentiable
    hopen hne ?_
  · refine ⟨Q, u, rfl, hu, fun t f => rfl, ?_⟩
    intro t f
    exact congrArg (fun A : InducedMap π t (permutedBlocks σ ρ) (permutedParameter σ (p t)) =>
      A.1 f) (hcross t)
  · rintro t ⟨h0, ht⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change G.den t • (u t • (E₂ t).1 ((P.num t).1 f)) =
      P.den t • (G.num t).1 ((E₁ t).1 f)
    have hp₁ : d t • (E₂ t).1 ((P.num t).1 f) =
        (P.den t * b t) • (E₂ t).1 ((U.num t).1 f) := by
      have h := congrArg (fun A : InducedMap π t (permutedBlocks τ π) (permutedParameter τ t) =>
        (E₂ t).1 (A.1 f)) (hPU t)
      change (E₂ t).1 ((d t • (P.num t).1) f) =
        (E₂ t).1 (((P.den t * b t) • (U.num t).1) f) at h
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul] at h
      exact h
    have hp₂ : d t • (P₀.num (p t)).1 ((E₁ t).1 f) =
        (P₀.den (p t) * (u t * b t)) • (E₂ t).1 ((U.num t).1 f) := by
      have h := congrArg (fun A : InducedMap ρ (p t) (permutedBlocks σ ρ) (permutedParameter σ (p t)) =>
        A.1 ((E₁ t).1 f)) (hP₀ (p t))
      change
        ((normalizingNumerator S σ es (p t) * U'.den (p t)) • (P₀.num (p t)).1) ((E₁ t).1 f) =
        ((P₀.den (p t) * normalizingDenominator S σ es a (p t)) •
          (U'.num (p t)).1) ((E₁ t).1 f) at h
      rw [LinearMap.smul_apply, LinearMap.smul_apply, ← hN, ← hden, hD, ← hcomm] at h
      exact h
    have hp₃ : P₀.den (p t) • (G.num t).1 ((E₁ t).1 f) =
        G.den t • (P₀.num (p t)).1 ((E₁ t).1 f) := by
      exact congrArg (fun A : InducedMap ρ (p t) (permutedBlocks σ ρ) (permutedParameter σ (p t)) =>
        A.1 ((E₁ t).1 f)) (hPG t)
    apply smul_right_injective _ (mul_ne_zero h0 ht)
    calc
      _ = (G.den t * u t * P₀.den (p t)) • (d t • (E₂ t).1 ((P.num t).1 f)) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = (P.den t * G.den t) • (d t • (P₀.num (p t)).1 ((E₁ t).1 f)) := by
        rw [hp₁, hp₂]
        simp only [smul_smul]
        congr 1
        ring
      _ = _ := by
        calc
          _ = (P.den t * d t) • (G.den t • (P₀.num (p t)).1 ((E₁ t).1 f)) := by
            simp only [smul_smul]
            congr 1
            ring
          _ = _ := by
            rw [← hp₃]
            simp only [smul_smul]
            congr 1
            ring

end Embeddings

/-- The coarse normalized operator presents the restriction of the normalized fine
operator to the source segment quotient, up to a nonvanishing scalar in the numerator. -/
def SegmentQuotientCoarseCompositionFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    let σ : Equiv.Perm (Fin (∑ i, (k i + 1))) := refinedPermutation (segmentBlockShape n k)
      (fun i => BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos) τ
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam : (Fin m → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    ∃ (E₁ : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t))
      (E₂ : ∀ t : Fin m → ℂ, InducedMap (permutedBlocks (B := SJ) τ J)
        (permutedParameter (B := SJ) τ t) (permutedBlocks (B := S₃) σ wρ)
        (permutedParameter (B := S₃) σ (wlam t)))
      (e₁ : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃)
      (e₂ : CompactChart F (permutedShape SJ τ) →ₗ[ℂ] CompactChart F (permutedShape S₃ σ)),
      (∀ t f, compactRestriction ((E₁ t).1 f) = e₁ (compactRestriction f)) ∧
      (∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f)) ∧
      (∀ t, Function.Injective (E₁ t).1) ∧ (∀ t, Function.Injective (E₂ t).1) ∧
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E₁ t).1 = LinearMap.range A₂.1) ∧
      ∀ P, IsNormalizedPresentation S c (B := SJ) τ J P →
        ∀ G, IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ wρ) wlam G →
        ∃ (Q : MeromorphicFamily J (permutedBlocks (B := S₃) σ wρ) id
            (fun t => permutedParameter (B := S₃) σ (wlam t)))
          (u : (Fin m → ℂ) → ℂ),
          Q.den = P.den ∧ (∀ t, u t ≠ 0) ∧
          (∀ t f, (Q.num t).1 f = u t • (E₂ t).1 ((P.num t).1 f)) ∧
          ∀ t f, G.den t • (Q.num t).1 f = Q.den t • (G.num t).1 ((E₁ t).1 f)

set_option maxHeartbeats 3000000 in
private theorem coarseCompositionFor_of_comparison
    (hcomp : SegmentQuotientComparisonFor F S)
    (hε : ∀ (c : Fˣ) xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hL : ∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + S.exponentRe x + S.exponentRe y) →
      (S.pairL xs ys).denominator z ≠ 0) :
    SegmentQuotientCoarseCompositionFor F S := by
  intro c m n k π hπ x J hJ τ w' σ μ S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂
  obtain ⟨⟨E₁, E₂, e₁, e₂, hE₁, hE₂, hi₁, hi₂, hrange, hU⟩, hsc⟩ :=
    hcomp c m n k π hπ x J hJ τ w'
  refine ⟨E₁, E₂, e₁, e₂, hE₁, hE₂, hi₁, hi₂, hrange, fun P hP G hG => ?_⟩
  have hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks (B := SJ) τ J) i).gkRep :=
    fun i => (hJ _).1.2
  exact exists_precomposition_of_coarse (B := SJ) (C := S₃) (π := J) (ρ := wρ)
    (τ := τ) (σ := σ) (a := c) (p := wlam) (hε c) E₁ E₂ e₁ e₂ hE₁ hE₂ hadm
    (exists_normalizingNumerator_ne_zero hL τ) hU hsc P hP G hG

/-- The segment-quotient comparison of normalized numerators over the two
archimedean fields. -/
def SegmentQuotientCoarseCompositionStatement : Prop :=
  SegmentQuotientCoarseCompositionFor ℝ realParameterSystem ∧
    SegmentQuotientCoarseCompositionFor ℂ complexParameterSystem

set_option maxHeartbeats 1500000 in
/-- Transport normalization through the induction-in-stages square on the segment slice. -/
theorem segmentQuotientCoarseComposition : SegmentQuotientCoarseCompositionStatement := by
  obtain ⟨_, hReal⟩ := segmentQuotientInputs_of_strict realParameterSystem
    strictLanglandsQuotientImage.1 realPairEpsilon_differentiable
    (fun _ _ _ _ hx hy => realPairLFactor_perm hx hy)
    (fun c _ _ _ _ hx hy z => realPairEpsilon_perm hx hy c _
      (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr c.ne_zero)) z)
    realLanglandsParameter_perm_of_discreteSeries realCompactFactor
  obtain ⟨_, hComplex⟩ := segmentQuotientInputs_of_strict complexParameterSystem
    strictLanglandsQuotientImage.2 complexPairEpsilon_differentiable
    (fun _ _ _ _ hx hy => complexPairLFactor_perm hx hy)
    (fun c _ _ _ _ hx hy z => complexPairEpsilon_perm hx hy c _ (nnnorm_pos.mpr c.ne_zero) z)
    (fun _ hb _ _ _ hd he => complexLanglandsParameter_perm hb hd he) complexCompactFactor
  exact ⟨coarseCompositionFor_of_comparison
      (comparisonFor_of_integralComparison hReal
        (fun c _ => realSegmentQuotientScalarComparison realLanglandsQuotientUnique c))
      realPairEpsilon_differentiable (fun xs ys z h => realPairLFactorRightHalfPlaneRegularity xs ys z h),
    coarseCompositionFor_of_comparison
      (comparisonFor_of_integralComparison hComplex (fun c _ => complexSegmentQuotientScalarComparison c))
      complexPairEpsilon_differentiable
      (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h)⟩

end Langlands.NormalizedIntertwining.Archimedean
