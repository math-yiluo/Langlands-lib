import Langlands.Global.AdelicRelativeSpectralAverage
import Langlands.Global.AdelicRelativeSpectralTransformProof
import Langlands.Global.AdelicWavePacketTranslationAnalyticReduction
import Langlands.Global.AdelicCanonicalL2Smoothing

/-! # Convolution of relative wave packets on the split-centre quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1400000

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace RelativeSpectralData

open Set RestrictionSplitCentre Langlands.QuotientIntegration Langlands.Analysis.Meromorphic

section Integrals

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Ad" => AdelicGroupPoints F G

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem continuous_packetIntegral {n k : ℕ} (ν : Measure (Fin n → ℝ))
    [IsFiniteMeasureOnCompacts ν] {c : Fin k → (Fin n → ℝ) → ℂ}
    {E : Fin k → (Fin n → ℝ) → Ad → ℂ}
    (hc : ∀ j, Continuous (c j)) (hcs : ∀ j, HasCompactSupport (c j))
    (hE : ∀ j, Continuous (Function.uncurry (E j))) :
    Continuous (fun g => ∫ x, ∑ j, c j x * E j x g ∂ν) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support («μ» := ν)
    (k := ⋃ j, tsupport (c j)) (isCompact_iUnion fun j => (hcs j).isCompact)
  · apply Continuous.continuousOn
    refine continuous_finsetSum _ fun j _ => ((hc j).comp continuous_snd).mul ?_
    exact (hE j).comp continuous_swap
  · intro g x _ hx
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (mem_iUnion.mpr ⟨j, h⟩)), zero_mul]

private theorem rightConvolution_packetIntegral {n k : ℕ} (ν : Measure (Fin n → ℝ))
    [IsFiniteMeasureOnCompacts ν] {kernel : Ad → ℂ} (hk : Continuous kernel)
    (hks : HasCompactSupport kernel) {c : Fin k → (Fin n → ℝ) → ℂ}
    {E : Fin k → (Fin n → ℝ) → Ad → ℂ}
    (hc : ∀ j, Continuous (c j)) (hcs : ∀ j, HasCompactSupport (c j))
    (hE : ∀ j, Continuous (Function.uncurry (E j))) (g : Ad) :
    rightConvolution F G kernel (fun g => ∫ x, ∑ j, c j x * E j x g ∂ν) g =
      ∫ x, ∑ j, c j x * rightConvolution F G kernel (E j x) g ∂ν := by
  let f (h : Ad) (x : Fin n → ℝ) := kernel h * ∑ j, c j x * E j x (g * h)
  have hfc : Continuous (Function.uncurry f) := by
    refine (hk.comp continuous_fst).mul (continuous_finsetSum _ fun j _ => ?_)
    exact ((hc j).comp continuous_snd).mul
      ((hE j).comp (continuous_snd.prodMk (continuous_const.mul continuous_fst)))
  have hfs : HasCompactSupport (Function.uncurry f) := by
    refine HasCompactSupport.intro (hks.isCompact.prod (isCompact_iUnion fun j => (hcs j).isCompact))
      (fun z hz => ?_)
    change kernel z.1 * ∑ j, c j z.2 * E j z.2 (g * z.1) = 0
    by_cases hs : z.1 ∈ tsupport kernel
    · rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
      rw [image_eq_zero_of_notMem_tsupport (fun hj => hz ⟨hs, mem_iUnion.mpr ⟨j, hj⟩⟩), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
  calc
    _ = ∫ h, ∫ x, f h x ∂ν ∂Measure.haar := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun h => (integral_const_mul _ _).symm
    _ = ∫ x, ∫ h, f h x ∂Measure.haar ∂ν := integral_integral_swap_of_hasCompactSupport hfc hfs
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change (∫ h, kernel h * ∑ j, c j x * E j x (g * h) ∂Measure.haar) = _
      simp only [Finset.mul_sum, mul_left_comm (kernel _)]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      · intro j _
        have hcj : Continuous (fun h => c j x * (kernel h * E j x (g * h))) :=
          continuous_const.mul (hk.mul ((hE j).comp (continuous_const.prodMk (continuous_const.mul continuous_id))))
        exact hcj.integrable_of_hasCompactSupport hks.mul_right.mul_left

end Integrals

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {I : Type} [Fintype I]
  {M : I → GroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  {X : ∀ i, InducingParabolic D (M i)} (S : RelativeSpectralData X)
  {ρ : ∀ i, RealCharacterParameter F (X i).P → Representation ℂ (AdelicGroupPoints F G) (X i).Space}

local notation "H" => AdelicGroupPoints F G

local notation "dh" => (Measure.haar : Measure H)
local notation "L" => Lp ℂ 2 (canonicalMeasure F G)
local notation "R" => canonicalL2RightAction F G centralSplitTorusCharacter D.hG

omit [Fintype I] in
private theorem weighted_finite (i : I) :
    IsFiniteMeasureOnCompacts ((S.κ : ℝ≥0∞) • spectralMeasure (S.m i)) := by
  let := isFiniteMeasureOnCompacts_spectralMeasure (S.m i)
  exact IsFiniteMeasureOnCompacts.smul _ ENNReal.coe_ne_top

variable {k : I → ℕ} {v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ}
  {c : ∀ i, Fin (k i) → (Fin (S.m i) → ℝ) → ℂ} {φ : AdelicGroupPoints F G → ℂ}
  {E : ∀ i, Fin (k i) → ComplexCharacterParameter F (X i).P → AdelicGroupPoints F G → ℂ}

private abbrev imParameter (i : I) (x : Fin (S.m i) → ℝ) :=
  imaginaryParameter F (X i).P (S.er i x : RealCharacterParameter F (X i).P)

private theorem packet_integral (hk : Continuous φ) (hks : HasCompactSupport φ)
    (hc : ∀ i j, Continuous (c i j)) (hcs : ∀ i j, HasCompactSupport (c i j))
    (hE : ∀ i j, Continuous (Function.uncurry fun x => E i j (S.imParameter i x))) (g : H) :
    rightConvolution F G φ (relativeTransformSum S.er S.nP S.κ c E) g =
      ∑ i, ((S.nP i : ℂ))⁻¹ * ∫ x, ∑ j, c i j x * rightConvolution F G φ (E i j (S.imParameter i x)) g
        ∂((S.κ : ℝ≥0∞) • spectralMeasure (S.m i)) := by
  let v (i : I) (z : AdelicGroupPoints F G) :=
    ∫ x, ∑ j, c i j x * E i j (S.imParameter i x) z ∂((S.κ : ℝ≥0∞) • spectralMeasure (S.m i))
  have hvc (i : I) : Continuous (v i) := by
    let := S.weighted_finite i
    exact continuous_packetIntegral ((S.κ : ℝ≥0∞) • spectralMeasure (S.m i)) (hc i) (hcs i) (hE i)
  change (∫ h, φ h * ∑ i, ((S.nP i : ℂ))⁻¹ * v i (g * h) ∂Measure.haar) = _
  simp only [Finset.mul_sum, mul_left_comm (φ _)]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    apply congrArg (((S.nP i : ℂ))⁻¹ * ·)
    let := S.weighted_finite i
    exact rightConvolution_packetIntegral ((S.κ : ℝ≥0∞) • spectralMeasure (S.m i)) hk hks (hc i) (hcs i) (hE i) g
  · intro i _
    have hvk : Continuous (fun h => ((S.nP i : ℂ))⁻¹ * (φ h * v i (g * h))) :=
      continuous_const.mul (hk.mul ((hvc i).comp (continuous_const.mul continuous_id)))
    exact hvk.integrable_of_hasCompactSupport hks.mul_right.mul_left

omit [Fintype I] in
private theorem continuations (hv : ∀ i j, (X i).IsForm (v i j)) :
    ∃ (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (X i).P → H → ℂ)
      (Ω : ∀ i, Set (ComplexCharacterParameter F (X i).P)),
      ∀ i, IsEisensteinContinuation (X i).hK (X i).r (X i).hA (X i).hT (v i) (E i) (Ω i) := by
  have hCont := (eisensteinTruncationImaginaryInputs_of_uniformAsymptotics
    localTruncatedEisensteinFamilyUniformAsymptotics).2.1
  have h := fun i => hCont F G (X i).P (M i) (X i).U (X i).A (X i).p (X i).iU (X i).l
    (X i).a (X i).r (X i).hA (X i).hT D.hG (X i).hUR D.K (X i).hK D.rho D.hsmooth D.hcalc
    D.hmax D.hrho (k i) (v i) (hv i)
  choose E Ω hE using h
  exact ⟨E, Ω, hE⟩

set_option maxHeartbeats 16000000

private theorem quotient_convolution {Ebar : S.Families →ₗᵢ[ℂ] L}
    {Φ : S.Families} (hΦ : S.Smooth k v c Φ) {Ω : ∀ i, Set (ComplexCharacterParameter F (X i).P)}
    (hE : ∀ i, IsEisensteinContinuation (X i).hK (X i).r (X i).hA (X i).hT (v i) (E i) (Ω i))
    (hv : ⇑(Ebar Φ) =ᵐ[canonicalMeasure F G] fun y => relativeTransformSum S.er S.nP S.κ c E y.out)
    (hφ : Integrable φ dh) :
    ⇑(∫ y, φ y • (R y (Ebar Φ) : L) ∂dh) =ᵐ[canonicalMeasure F G]
      fun z => rightConvolution F G φ (relativeTransformSum S.er S.nP S.κ c E) z.out := by
  let u := relativeTransformSum S.er S.nP S.κ c E
  let Γ := canonicalRationalSubgroup F G
  have hd (g : H) : u (LeftCosetSpace.mk Γ g).out = u g :=
    relativeTransformSum_descent (fun i => (X i).iU) (fun i => (X i).r)
      (fun i => (X i).hA) (fun i => (X i).hT) D.hG (fun i => (X i).hK) (fun i => (X i).hUR)
      D.rho D.hsmooth D.hcalc S.er S.nP S.κ c v E Ω hΦ.1 hΦ.2.1
      (fun i => (hE i).1) (fun i => (hE i).2.1) (fun i => (hE i).2.2) g
  have hu : ∀ a ∈ Γ, ∀ g, u (a * g) = u g := by
    intro a ha g
    have he : LeftCosetSpace.mk Γ g = LeftCosetSpace.mk Γ (a * g) :=
      (LeftCosetSpace.mk_eq_mk_iff Γ _ _).mpr (by simpa only [mul_inv_cancel_right] using ha)
    exact (hd (a * g)).symm.trans ((congrArg (fun q => u q.out) he.symm).trans (hd g))
  have h := canonicalL2IntegratedAction_ae_eq D.hG φ hφ (Ebar Φ)
  rw [canonicalL2Smoothing_eq_rightConvolution D.hG hu hv] at h
  exact h

/-- If a family is the fibrewise test-function convolution of a smooth packet,
its transform is the integrated translate of the original packet. -/
theorem convolution_comparison (hN : 0 < D.N) {Ebar : S.Families →ₗᵢ[ℂ] L}
    (packet : ∀ (Φ : S.Families) (k : I → ℕ) (v : ∀ i, Fin (k i) → H → ℂ)
      (c : ∀ i, Fin (k i) → (Fin (S.m i) → ℝ) → ℂ), S.Smooth k v c Φ →
      ∀ (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (X i).P → H → ℂ)
        (Ω : ∀ i, Set (ComplexCharacterParameter F (X i).P)),
        (∀ i, Set.range (imaginaryParameter F (X i).P) ⊆ Ω i) →
        (∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (Ω i)) →
        (∀ i j, ∃ r : ℝ, ∀ lam, (X i).r.IsRegularParameter (X i).hA (X i).hT r lam →
          E i j lam = (X i).hK.eisensteinSeries (v i j) lam) →
        ⇑(Ebar Φ) =ᵐ[canonicalMeasure F G] fun y => relativeTransformSum S.er S.nP S.κ c E y.out)
    {Φ : S.Families} (hΦ : S.Smooth k v c Φ)
    (hφ : ImaginaryAction.Test D φ) (Ψ : S.Families)
    (hΨ : ∀ i, ∀ᵐ x ∂S.measure i, (X i).Represents (Ψ.val i x)
      (fun g => ∑ j, c i j x * (X i).hK.inducedConvolution (S.imParameter i x) φ (v i j) g)) :
    Ebar Ψ = ∫ y, φ y • (R y (Ebar Φ) : L) ∂dh := by
  classical
  have h0 := continuations (X := X) (v := v) hΦ.1
  let E := h0.choose
  let Ω := h0.choose_spec.choose
  have hE : ∀ i, IsEisensteinContinuation (X i).hK (X i).r (X i).hA (X i).hT (v i) (E i) (Ω i) :=
    h0.choose_spec.choose_spec
  have hCov := imaginaryEisensteinConvolution_of_meromorphicContinuation eisensteinMeromorphicContinuation
  have hAnalytic (i : I) (j : Fin (k i)) :=
    hCov F G (X i).P (M i) (X i).U (X i).A (X i).p (X i).iU (X i).l (X i).a (X i).r
      (X i).hA (X i).hT D.hG (X i).hUR D.K (X i).hK D.rho D.hsmooth D.hcalc hN D.hmax D.hrho
      (v i j) (hΦ.1 i j).1 (E i j) (Ω i) (hE i).1 ((hE i).2.1 j) ((hE i).2.2 j)
  have hEc (i : I) (j : Fin (k i)) : Continuous (Function.uncurry fun x => E i j (S.imParameter i x)) := by
    let e := (X i).e.symm.toLinearMap.comp
      ((relativeParameterSpace (F := F) (X i).p).subtype.comp (S.er i).toLinearMap)
    have he : Continuous e := e.continuous_of_finiteDimensional
    have h := ((hAnalytic i j).1 (X i).n (X i).e).comp ((he.comp continuous_fst).prodMk continuous_snd)
    change Continuous fun p : (Fin (S.m i) → ℝ) × H =>
      E i j (imaginaryParameter F (X i).P (S.er i p.1)) p.2
    simpa only [Function.comp_def, Function.uncurry, e, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.subtype_apply, LinearEquiv.apply_symm_apply] using h
  choose m u b hu hcu using fun i j => ImaginaryAction.finite_convolution (X i) (hΦ.1 i j) hφ
  let J (i : I) := Σ j : Fin (k i), Fin (m i j)
  let k' (i : I) := Fintype.card (J i)
  let idx (i : I) : J i ≃ Fin (k' i) := Fintype.equivFin (J i)
  let v' (i : I) (q : Fin (k' i)) := u i ((idx i).symm q).1 ((idx i).symm q).2
  let c' (i : I) (q : Fin (k' i)) (x : Fin (S.m i) → ℝ) :=
    c i ((idx i).symm q).1 x * b i ((idx i).symm q).1 ((idx i).symm q).2 (S.imParameter i x)
  have hv' : ∀ i q, (X i).IsForm (v' i q) := fun i q => hu i ((idx i).symm q).1 ((idx i).symm q).2
  have hΨ' : S.Smooth k' v' c' Ψ := by
    refine ⟨hv', ?_, ?_⟩
    · intro i q
      let j := (idx i).symm q
      exact ⟨(hΦ.2.1 i j.1).1.mul (contDiff_comp_imaginaryParameter_relative (X i).e
        (S.er i) ((hcu i j.1).1 j.2) (Set.subset_univ _)), (hΦ.2.1 i j.1).2.mul_right⟩
    · intro i
      filter_upwards [hΨ i] with x hx
      have he : (fun g => ∑ j, c i j x * (X i).hK.inducedConvolution (S.imParameter i x) φ (v i j) g) =
          fun g => ∑ q, c' i q x * v' i q g := by
        funext g
        trans ∑ j, ∑ q, (c i j x * b i j q (S.imParameter i x)) * u i j q g
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hconv : (X i).hK.inducedConvolution (S.imParameter i x) φ (v i j) g =
              ∑ q, b i j q (S.imParameter i x) * u i j q g := (hcu i j).2 (S.imParameter i x) g
          rw [hconv, Finset.mul_sum]
          simp only [mul_assoc]
        rw [← Fintype.sum_sigma']
        exact Fintype.sum_equiv (idx i) _ _ fun z => congrArg
          (fun a : J i => (c i a.1 x * b i a.1 a.2 (S.imParameter i x)) * u i a.1 a.2 g)
          ((idx i).symm_apply_apply z).symm
      rw [he] at hx
      exact hx
  have h0' := continuations (X := X) (v := v') hv'
  let E' := h0'.choose
  let Ω' := h0'.choose_spec.choose
  have hE' : ∀ i, IsEisensteinContinuation (X i).hK (X i).r (X i).hA (X i).hT (v' i) (E' i) (Ω' i) :=
    h0'.choose_spec.choose_spec
  have hSub (i : I) (j : Fin (k i)) : IsEisensteinContinuation (X i).hK (X i).r (X i).hA (X i).hT
      (u i j) (fun q => E' i (idx i ⟨j, q⟩)) (Ω' i) := by
    refine ⟨(hE' i).1, fun q g => (hE' i).2.1 _ g, fun q => ?_⟩
    obtain ⟨B, hB⟩ := (hE' i).2.2 (idx i ⟨j, q⟩)
    have hvsub : v' i (idx i ⟨j, q⟩) = u i j q :=
      congrArg (fun z : J i => u i z.1 z.2) ((idx i).symm_apply_apply ⟨j, q⟩)
    refine ⟨B, fun lam hlam => ?_⟩
    change E' i (idx i ⟨j, q⟩) lam = (X i).hK.eisensteinSeries (u i j q) lam
    rw [hB lam hlam, hvsub]
  have hCE (i : I) (j : Fin (k i)) (x : Fin (S.m i) → ℝ) (g : H) :
      rightConvolution F G φ (E i j (S.imParameter i x)) g =
        ∑ q, b i j q (S.imParameter i x) * E' i (idx i ⟨j, q⟩) (S.imParameter i x) g :=
    (hAnalytic i j).2 φ hφ.1 hφ.2.1 (m i j) (u i j) (b i j) _ (Ω' i) (fun q => (hu i j q).1)
      (hcu i j) (hSub i j) (S.er i x) g
  have hsum (g : H) : rightConvolution F G φ (relativeTransformSum S.er S.nP S.κ c E) g =
      relativeTransformSum S.er S.nP S.κ c' E' g := by
    rw [S.packet_integral hφ.1 hφ.2.1 (fun i j => (hΦ.2.1 i j).1.continuous)
      (fun i j => (hΦ.2.1 i j).2) hEc g]
    unfold relativeTransformSum
    refine Finset.sum_congr rfl fun i _ => congrArg (((S.nP i : ℂ))⁻¹ * ·) ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (∑ j, c i j x * rightConvolution F G φ (E i j (S.imParameter i x)) g) =
      ∑ q, c' i q x * E' i q (S.imParameter i x) g
    calc
      _ = ∑ j, ∑ q, (c i j x * b i j q (S.imParameter i x)) * E' i (idx i ⟨j, q⟩) (S.imParameter i x) g := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hCE i j x g, Finset.mul_sum]
        simp only [mul_assoc]
      _ = _ := by
        rw [← Fintype.sum_sigma']
        refine Fintype.sum_equiv (idx i) _ _ fun z => ?_
        have hz : c' i (idx i z) x = c i z.1 x * b i z.1 z.2 (S.imParameter i x) :=
          congrArg (fun q : J i => c i q.1 x * b i q.1 q.2 (S.imParameter i x)) ((idx i).symm_apply_apply z)
        exact congrArg (fun a : ℂ => a * E' i (idx i z) (S.imParameter i x) g) hz.symm
  have hL := packet Ψ k' v' c' hΨ' E' Ω' (fun i => (hE' i).1) (fun i => (hE' i).2.1)
    (fun i => (hE' i).2.2)
  have hv := packet Φ k v c hΦ E Ω (fun i => (hE i).1) (fun i => (hE i).2.1)
    (fun i => (hE i).2.2)
  have hR := S.quotient_convolution (Ebar := Ebar) hΦ hE hv
    (hφ.1.integrable_of_hasCompactSupport hφ.2.1)
  apply Lp.ext
  filter_upwards [hL, hR] with z hz hz'
  exact hz.trans ((hsum z.out).symm.trans hz'.symm)

end RelativeSpectralData
end Langlands.Global
