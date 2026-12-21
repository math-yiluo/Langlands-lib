import Langlands.Endoscopy.CoTempered.ChamberNormalization
import Langlands.LocalFactor.CommonClosureSpectralAnalyticProof
import Langlands.LocalFactor.CommonClosureGammaAnalytic
import Langlands.Endoscopy.Parameter.TemperedProduct

/-! # Division by the meromorphic normalization factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology Parameter Parameter.LocalKind GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open NonabelianSystem.DeligneHenniart Langlands.Endoscopy.LocalFactor

universe u g r

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem pair_gamma (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    (A : Pair.{u,u} F E) (hA : A.toFiniteRepresentation.IsContinuous)
    (Φ : GeometricFrobenius F E) :
    let z := normalizedSystem.{u,u} F
    let f := modifiedGamma F E z.val.1 z.val.2 z.property ψ μ A hA Φ
    Meromorphic f ∧ ∀ t, ∀ᶠ s in 𝓝[≠] t, f s ≠ 0 := by
  intro z f
  have hl (a t : ℂ) : MeromorphicAt (fun s => pairL F E A Φ (a + s)) t :=
    shifted_meromorphic _ _ (card_gt_one F E) a t
  constructor
  · intro t
    have he := CommonClosureGammaAnalytic.conditionalEpsilonValue_analyticAt F z.val.1 z.val.2
      z.property E ψ μ A hA Φ t (commonClosureSpectralAnalytic F z.val.1 z.val.2
        z.property E ψ μ _ t)
    have h₀ := hl 0 t
    simp only [zero_add] at h₀
    exact (he.meromorphicAt.mul (hl 1 t)).div h₀
  · intro t
    have hn (a : ℂ) : ∀ᶠ s in 𝓝[≠] t, pairL F E A Φ (a + s) ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hl a t)).mp
        (shifted_finiteOrder _ _ (card_gt_one F E) a t)
    filter_upwards [hn 1, hn 0] with s h₁ h₀
    rw [zero_add] at h₀
    simp only [f, modifiedGamma, arthurGamma]
    exact div_ne_zero (mul_ne_zero (Units.ne_zero _) h₁) h₀

private theorem twice_punctured (t : ℂ) :
    Tendsto (fun s : ℂ => 2 * s) (𝓝[≠] t) (𝓝[≠] (2 * t)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have h : Continuous (fun s : ℂ => 2 * s) := by fun_prop
    exact h.continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun he => (show s ≠ t from hs) (mul_left_cancel₀ two_ne_zero he)

set_option maxHeartbeats 600000 in
private theorem graded_meromorphic {m n d : ℕ} {ψ : AdditiveCharacter F (baseExtension F)}
    (μ : SelfDualMeasure F (baseExtension F) ψ)
    (A : ARep nonarchimedean (weilSubgroup F E) m)
    (Y : LRep nonarchimedean (weilSubgroup F E) n)
    (T : LRep nonarchimedean (weilSubgroup F (baseExtension F)) d)
    (I : InversionFields ψ) :
    Meromorphic (gradedMultiplier μ A Y T I) ∧
    ∀ t, ∀ᶠ s in 𝓝[≠] t, gradedMultiplier μ A Y T I s ≠ 0 := by
  let K := baseExtension F
  let Φ := parameterFrobenius F K
  let B := GradedPair.induced F K E bot_le (mixedPair A Y)
  have hw : B.weight = 1 := rfl
  have hm : Meromorphic (inducedMixed μ A Y) ∧ ∀ t, ∀ᶠ s in 𝓝[≠] t, inducedMixed μ A Y s ≠ 0 := by
    let z := normalizedSystem.{u,u} F
    let f := modifiedGamma F K z.val.1 z.val.2 z.property ψ μ.val B.pair B.cont Φ
    have he : inducedMixed μ A Y = f := by
      funext s
      change f (B.weight * s) = f s
      rw [hw, Nat.cast_one, one_mul]
    rw [he]
    exact pair_gamma ψ μ.val B.pair B.cont Φ
  have hp : Meromorphic (normalizedGamma.{u,u} F K T ψ μ.val) ∧
      ∀ t, ∀ᶠ s in 𝓝[≠] t, normalizedGamma.{u,u} F K T ψ μ.val s ≠ 0 :=
    pair_gamma ψ μ.val (artinFactorPair F K T) (artinFactorPair_continuous F K T) Φ
  constructor
  · intro t
    have hc := (hp.1 (2 * t)).comp_analyticAt (g := fun s : ℂ => 2 * s) (x := t) (by fun_prop)
    exact ((MeromorphicAt.const (weylLambda μ I : ℂ) t).mul ((hm.1 t).mul hc).inv).inv
  · intro t
    filter_upwards [hm.2 t, (twice_punctured t).eventually (hp.2 (2 * t))] with s hs hs'
    exact inv_ne_zero (mul_ne_zero (Units.ne_zero (weylLambda μ I))
      (inv_ne_zero (mul_ne_zero hs hs')))
end

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem unscale_unique {F : Fiber.{g,r} G} (B : F.Bottom)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Raw.unscale B a b).Multiplied B a b ∧
    ∀ K : Raw F, K.Multiplied B a b → K = Raw.unscale B a b := by
  constructor
  · constructor
    · intro f
      change F.maximal f = a • a⁻¹ • F.maximal f
      rw [smul_inv_smul₀ ha]
    · intro f
      change B f = b • b⁻¹ • B f
      rw [smul_inv_smul₀ hb]
  · rintro ⟨J, J₀⟩ ⟨h, h₀⟩
    unfold Raw.unscale
    congr 1
    · refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
      change J f = a⁻¹ • F.maximal f
      rw [h f, inv_smul_smul₀ ha]
    · refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
      change J₀ f = b⁻¹ • B f
      rw [h₀ f, inv_smul_smul₀ hb]

private theorem unscale_regular {F : ℂ → Fiber.{g,r} G}
    (H : Charts F) (B : ∀ s, (F s).Bottom) {a b : ℂ → ℂ}
    (ha : Meromorphic a) (hb : Meromorphic b)
    (h : H.RawRegular (fun s => ⟨(F s).maximal, B s⟩)) :
    H.RawRegular (fun s => Raw.unscale (B s) (a s) (b s)) := by
  let K : ∀ s, Raw (F s) := fun s => ⟨(F s).maximal, B s⟩
  let J := fun s => Raw.unscale (B s) (a s) (b s)
  have he (f l) : H.afterInclusion J f l = b⁻¹ * H.afterInclusion K f l := by
    funext s
    simp only [Charts.afterInclusion, J, K, Raw.unscale, Representation.IntertwiningMap.smul_apply,
      map_smul, smul_eq_mul, Pi.mul_apply, Pi.inv_apply]
  have he' (f l) : H.beforeInclusion J f l = a⁻¹ * H.beforeInclusion K f l := by
    funext s
    simp only [Charts.beforeInclusion, J, K, Raw.unscale, Representation.IntertwiningMap.smul_apply,
      map_smul, smul_eq_mul, Pi.mul_apply, Pi.inv_apply]
  change H.RawRegular J
  constructor
  · intro f l
    rw [he, he']
    exact ⟨fun t ht => (hb t).inv.mul ((h.1 f l).1 t ht),
      fun t ht => (ha t).inv.mul ((h.1 f l).2 t ht)⟩
  · filter_upwards [h.2, (ha 0).inv.eventually_continuousAt,
      (hb 0).inv.eventually_continuousAt] with s hs hs₁ hs₂
    intro f l
    rw [he, he']
    exact ⟨hs₂.mul (hs f l).1, hs₁.mul (hs f l).2⟩
end

/-- Recover the two maps on punctured neighborhoods by the actual graded multipliers. -/
theorem chamberNormalization : ChamberNormalizationStatement.{u,g,r} := by
  intro X μ d T I a b
  have ha := graded_meromorphic μ X.gl (associatedArtinRep X.ψ₀) T I
  have hb := graded_meromorphic μ X.gl X.φπ₀ T I
  refine ⟨ha.1, hb.1, ?_⟩
  intro G _ _ _ F H B J
  refine ⟨unscale_regular H B ha.1 hb.1, ?_⟩
  intro z
  filter_upwards [ha.2 z, hb.2 z] with s h₁ h₂
  exact ⟨h₁, h₂, unscale_unique (B s) h₁ h₂⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
