import Langlands.Endoscopy.CoTempered.MixedMiddleFactors
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus
import Langlands.Representation.NormalizedIntertwining.PresentationChamberUniqueness
import Langlands.Representation.NormalizedIntertwining.RefinementPresentationPullback

/-! # Reference normalization for a refined induction -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis MeasureTheory
open NormalizedIntertwining

universe u l

private theorem change_normalization {V : Type*} [AddCommGroup V] [Module ℂ V]
    {N D N' D' a b d m : ℂ} {P M : V} (hn : N' ≠ 0)
    (hunit : a * N * D' = b * N' * D)
    (hP : (N' * m) • P = (d * D') • M) :
    (N * m) • (a • P) = (b * d * D) • M := by
  apply smul_right_injective _ hn
  calc
    _ = (a * N) • ((N' * m) • P) := by
      simp only [smul_smul]
      congr 1
      ring
    _ = (a * N * D' * d) • M := by
      rw [hP, smul_smul]
      congr 1
      ring
    _ = _ := by
      simp only [hunit, smul_smul]
      congr 1
      ring

private theorem bijective_transport {X Y Z W : Type*} {f : X → Y} {g : Y → Z}
    {h : Z → W} {k : X → W} (hf : Function.Bijective f) (hg : Function.Bijective g)
    (hh : Function.Bijective h) (hk : ∀ x, k x = h (g (f x))) : Function.Bijective k := by
  have he : k = h ∘ g ∘ f := funext hk
  rw [he]
  exact hh.comp (hg.comp hf)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ} {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- For coarse blocks presented by induction, a bijective fine value descends to a
bijective reference-normalized value whenever the normalizers differ by a unit. -/
theorem IsRefinementUnit.exists_bijective_referenceValue
    {B : BlockShape n} {S : BlockRefinement B} {w : Equiv.Perm (Fin B.length)}
    {π ρ : NormalizedIntertwining.Blocks.{u,max u l} 𝕋 B}
    {δ : ∀ i, NormalizedIntertwining.Blocks.{u,max u l} 𝕋 (S i)}
    {v : ∀ i, Fin (S i).length → ℝ} {s : Fin B.length → ℂ}
    (hu : IsRefinementUnit.{u,l} F ψ ν B S w ρ δ v s)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology; (π i).IsAdmissible)
    (E : ∀ i, π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i))
    (hf : ∃ A, IsNormalizedValue.{u,l} F ψ ν (refinedPermutation B S w)
      (Parabolic.flattenedSmoothFamily F 𝕋 B S δ) (refinedParameter B S v s) A ∧
      Function.Bijective A) :
    ∃ R, IsValueAt (IsReferenceNormalizedPresentation.{u,l} F ψ ν w π ρ) s R ∧
      Function.Bijective R := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let μ : Measure F.Carrier := ν.val.measure
  let : μ.IsAddHaarMeasure := ν.val.isAddHaar
  let τ := refinedPermutation B S w
  let t := refinedParameter B S v
  let source := fun q => refinementSourceEquiv 𝕋 B S π δ v q E
  let target := fun q => refinementTargetEquiv 𝕋 B S w π δ v q E
  obtain ⟨_, ⟨P', ⟨L', e', M', hL', hM', heq⟩, hreg, rfl⟩, hbij⟩ := hf
  obtain ⟨L, e, hL, a, b, ha, hb, U, hU, hne, hunit⟩ := hu L' e' hL'
  have hregM : ∃ q, M'.IsRegularAt (t q) :=
    exists_regular_refinedParameter_of_unnormalized 𝕋 B S w δ v M' (μ := μ) hM'
  let M := refinementPullback 𝕋 B S w π δ v E M' hregM
  have hM : IsSelfDualUnnormalizedPresentation.{u,l} F ψ ν w π M :=
    isUnnormalizedPresentation_refinementPullback 𝕋 B S w π δ v E M' hregM (μ := μ) hM' hπ
  let P := refinementPullback 𝕋 B S w π δ v E P' ⟨s, hreg⟩
  have hden : regularEval 𝕋 b s * P.denAt s ≠ 0 := by
    apply mul_ne_zero hb
    dsimp only [P]
    rw [refinementPullback_denAt]
    exact hreg
  let Q := P.scale a b ⟨s, hden⟩
  have hpull (q : Fin B.length → ℂ) :
      (normalizingNumerator 𝕋 τ L' (t q) * M.denAt q) • P.num q =
      (P.denAt q * normalizingDenominator 𝕋 τ L' e' (t q)) • M.num q := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change ((normalizingNumerator 𝕋 τ L' (t q) * M.denAt q) • P.num q) f =
      ((P.denAt q * normalizingDenominator 𝕋 τ L' e' (t q)) • M.num q) f
    simp only [Representation.IntertwiningMap.smul_apply, M, P,
      refinementPullback_denAt, refinementPullback_num_apply]
    have h := DFunLike.congr_fun (heq (t q)) (source q f)
    simp only [Representation.IntertwiningMap.smul_apply] at h
    simpa only [map_smul] using congrArg (fun y => (target q).symm y) h
  refine ⟨Q.value s, ⟨Q, ⟨L, e, M, hL, hM, ?_⟩, hden, rfl⟩, ?_⟩
  · apply Q.smul_num_eq_of_isOpen M (fun q => normalizingNumerator 𝕋 w L q * M.denAt q)
      (fun q => Q.denAt q * normalizingDenominator 𝕋 w L e q)
      ((analyticOnNhd_normalizingNumerator w L).mul (analyticOnNhd_regularEval _ _))
      ((analyticOnNhd_regularEval _ _).mul (analyticOnNhd_normalizingDenominator w L e)) hU hne
    intro q hq
    exact change_normalization (hunit q hq).1 (hunit q hq).2 (hpull q)
  · let c := regularEval 𝕋 a s / regularEval 𝕋 b s
    have hc : c ≠ 0 := div_ne_zero ha hb
    have hQ : Q.value s = c • P.value s := by
      dsimp only [Q, c, RationalFamily.value]
      rw [RationalFamily.scale_denAt, RationalFamily.scale_num]
      simp only [mul_inv_rev, div_eq_mul_inv, smul_smul]
      congr 1
      ring
    have hP : Function.Bijective (P.value s) := by
      refine bijective_transport (f := source s) (h := (target s).symm)
        (source s).bijective hbij (target s).symm.bijective ?_
      intro f
      dsimp only [P, source, target]
      rw [refinementPullback_value_apply]
    rw [hQ]
    exact (LinearEquiv.smulOfNeZero ℂ _ c hc).bijective.comp hP

end Langlands.Endoscopy.CoTempered.MixedOperators
