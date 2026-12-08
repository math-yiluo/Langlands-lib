import Langlands.Representation.Archimedean.RealBlockMultiplierAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCompactPresentationTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactExponentTransportProof

/-!
# Proof of transfer from fixed real compact coordinates

Weak analyticity along lines extends compact and Lie equivariance across the
zeros of the original denominator.
-/

noncomputable section

open Filter
open scoped Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open RealBlockMultiplierAnalytic

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem eq_of_weaklyAnalyticAt_of_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f g : ℂ → V} {z₀ : ℂ}
    (hf : ∀ z, IsWeaklyAnalyticAt f z) (hg : ∀ z, IsWeaklyAnalyticAt g z)
    (heq : f =ᶠ[𝓝 z₀] g) (z : ℂ) : f z = g z := by
  apply Module.eval_apply_injective ℂ
  ext ℓ
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
    (fun t _ => hf t ℓ) (fun t _ => hg t ℓ)
    (heq.mono fun t ht => congrArg ℓ ht)) z

private theorem weaklyAnalyticAt_apply_affine
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {A : ℂ → V →ₗ[ℂ] W} {z₀ : ℂ}
    (hA : ∀ v, IsWeaklyAnalyticAt (fun z => A z v) z₀) (v w : V) :
    IsWeaklyAnalyticAt (fun z => A z ((1 - z) • v + z • w)) z₀ := by
  intro ℓ
  have hz : AnalyticAt ℂ (fun z : ℂ => z) z₀ := analyticAt_id
  have h₁ : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z₀ := analyticAt_const
  simp only [map_add, map_smul, smul_eq_mul]
  exact ((h₁.fun_sub hz).fun_mul (hA v ℓ)).fun_add (hz.fun_mul (hA w ℓ))

private theorem weaklyAnalyticAt_affine_apply
    {W : Type*} [AddCommGroup W] [Module ℂ W] {f : ℂ → W} {z₀ : ℂ}
    (hf : IsWeaklyAnalyticAt f z₀) (A B : Module.End ℂ W) :
    IsWeaklyAnalyticAt (fun z => (1 - z) • A (f z) + z • B (f z)) z₀ := by
  intro ℓ
  have hz : AnalyticAt ℂ (fun z : ℂ => z) z₀ := analyticAt_id
  have h₁ : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z₀ := analyticAt_const
  simp only [map_add, map_smul, smul_eq_mul]
  exact ((h₁.fun_sub hz).fun_mul (hf (ℓ.comp A))).fun_add (hz.fun_mul (hf (ℓ.comp B)))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem realCompactPresentationTransfer : RealCompactPresentationTransferStatement := by
  intro N B π σ P x s d T hd hds hT hcmp
  let π' := permutedBlocks σ π
  let A (t : Fin B.length → ℂ) : inducedKFinite π t →ₗ[ℂ]
      inducedKFinite π' (permutedParameter σ t) :=
    (changeExponents (permutedShape B σ) π' (permutedParameter σ x) (permutedParameter σ t)).comp
      ((T t).comp (changeExponents B π t x))
  have hchart (t) (f : inducedKFinite π t) :
      compactRestriction (A t f) = compactRestriction (T t (changeExponents B π t x f)) := by
    exact compactRestriction_changeExponents (permutedShape B σ) π'
      (permutedParameter σ x) (permutedParameter σ t) (T t (changeExponents B π t x f))
  have hcleared (t) : P.den t • A t = d t • (P.num t).1 := by
    ext f : 1
    apply compactRestriction_injective (permutedParameter σ t)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, hchart]
    have h := hcmp t (changeExponents B π t x f)
    rw [compactRestriction_changeExponents] at h
    exact h.trans (congrArg (d t • ·) (P.chart t f).symm)
  have hmem (t) (ht : P.den t ≠ 0) : A t ∈
      HarishChandraPair.coefficientIntertwiners (inducedRep π t) (inducedLie π t)
        (inducedRep π' (permutedParameter σ t)) (inducedLie π' (permutedParameter σ t)) := by
    have h : A t = (P.den t)⁻¹ • (d t • (P.num t).1) := by
      rw [← hcleared, inv_smul_smul₀ ht]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (P.num t).2)
  obtain ⟨r, hr⟩ := P.den_ne_zero
  have htotal (t) : A t ∈
      HarishChandraPair.coefficientIntertwiners (inducedRep π t) (inducedLie π t)
        (inducedRep π' (permutedParameter σ t)) (inducedLie π' (permutedParameter σ t)) := by
    let v : ℂ → Fin B.length → ℂ := fun z => t + z • (r - t)
    have hv : Differentiable ℂ v := by fun_prop
    have hne : ∀ᶠ z in 𝓝 (1 : ℂ), P.den (v z) ≠ 0 :=
      (P.den_differentiable.comp hv).continuous.continuousAt.eventually_ne
        (by simpa [v, one_smul ℂ] using hr)
    let t' := permutedParameter σ t
    let C (z : ℂ) : inducedKFinite π t →ₗ[ℂ] inducedKFinite π' t' :=
      (changeExponents (permutedShape B σ) π' (permutedParameter σ (v z)) t').comp
        ((A (v z)).comp (changeExponents B π t (v z)))
    have hC (z f) : IsWeaklyAnalyticAt (fun w => C w f) z := by
      intro ℓ
      let ℓ' := ℓ.comp (changeExponents (permutedShape B σ) π' (permutedParameter σ x) t')
      have h := (hT (changeExponents B π t x f) ℓ').comp hv
      apply (h.analyticAt z).congr
      filter_upwards with w
      change ℓ (changeExponents (permutedShape B σ) π' (permutedParameter σ x) t'
          (T (v w) (changeExponents B π t x f))) =
        ℓ (changeExponents (permutedShape B σ) π' (permutedParameter σ (v w)) t'
          (changeExponents (permutedShape B σ) π' (permutedParameter σ x)
            (permutedParameter σ (v w)) (T (v w)
              (changeExponents B π (v w) x (changeExponents B π t (v w) f)))))
      rw [changeExponents_changeExponents π t (v w) x f, changeExponents_changeExponents π']
    have hC0 (f : inducedKFinite π t) : C 0 f = A t f := by
      have hv0 : v 0 = t := by simp [v, zero_smul ℂ]
      calc
        C 0 f = changeExponents (permutedShape B σ) π' t' t'
            (A t (changeExponents B π t t f)) :=
          congrArg (fun p => changeExponents (permutedShape B σ) π'
            (permutedParameter σ p) t' (A p (changeExponents B π t p f))) hv0
        _ = A t f := by rw [changeExponents_self π, changeExponents_self π']
    apply HarishChandraPair.mem_coefficientIntertwiners.mpr
    constructor
    · intro k f
      have h : (fun z => C z (inducedRep π t k f)) =ᶠ[𝓝 (1 : ℂ)]
          fun z => inducedRep π' t' k (C z f) := by
        filter_upwards [hne] with z hz
        have hk := (HarishChandraPair.mem_coefficientIntertwiners.mp (hmem (v z) hz)).1
        simp only [C, LinearMap.comp_apply, changeExponents_comm_inducedRep, hk]
      have h' := eq_of_weaklyAnalyticAt_of_eventuallyEq
        (fun z => hC z _) (fun z ℓ => hC z f (ℓ.comp (inducedRep π' t' k))) h 0
      simpa only [hC0] using h'
    · intro X f
      let L := inducedLie π t X
      let L' := inducedLie π' t' X
      let M := transportedInducedLie B π t (t + (r - t)) X
      let M' := transportedInducedLie (permutedShape B σ) π' t'
        (t' + permutedParameter σ (r - t)) X
      have hl (z) : transportedInducedLie B π t (v z) X = (1 - z) • L + z • M :=
        compactExponentTransport N B π t (r - t) z X
      have hl' (z) : transportedInducedLie (permutedShape B σ) π' t'
          (permutedParameter σ (v z)) X = (1 - z) • L' + z • M' :=
        compactExponentTransport N (permutedShape B σ) π' t' (permutedParameter σ (r - t)) z X
      have h : (fun z => C z ((1 - z) • L f + z • M f)) =ᶠ[𝓝 (1 : ℂ)]
          fun z => (1 - z) • L' (C z f) + z • M' (C z f) := by
        filter_upwards [hne] with z hz
        have hk := (HarishChandraPair.mem_coefficientIntertwiners.mp (hmem (v z) hz)).2 X
        simp only [← LinearMap.smul_apply, ← LinearMap.add_apply, ← hl, ← hl']
        simp only [C, transportedInducedLie, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          changeExponents_changeExponents, changeExponents_self, hk]
      have h' := eq_of_weaklyAnalyticAt_of_eventuallyEq
        (fun z => weaklyAnalyticAt_apply_affine (hC z) (L f) (M f))
        (fun z => weaklyAnalyticAt_affine_apply (hC z f) L' M') h 0
      simpa [hC0, L, L'] using h'
  let R₀ : inducedKFinite π x →ₗ[ℂ] CompactChart ℝ B := compactRestriction
  obtain ⟨L, hL⟩ := R₀.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective x))
  let R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ) := {
    den := d
    den_differentiable := hd
    den_ne_zero := ⟨s, hds⟩
    chartNumerator := fun t => compactRestriction.comp ((T t).comp L)
    chartNumerator_differentiable := by
      intro φ k m
      exact hT (L φ) (LinearMap.proj m ∘ₗ LinearMap.proj k ∘ₗ compactRestriction)
    num := fun t => ⟨A t, htotal t⟩
    chart := by
      intro t f
      have h := LinearMap.congr_fun hL (changeExponents B π t x f)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, R₀,
        compactRestriction_changeExponents] at h
      exact (hchart t f).trans (congrArg (fun g => compactRestriction (T t g)) h.symm) }
  exact ⟨R, hds, fun t => Subtype.ext (hcleared t)⟩

end Langlands.NormalizedIntertwining.Archimedean
