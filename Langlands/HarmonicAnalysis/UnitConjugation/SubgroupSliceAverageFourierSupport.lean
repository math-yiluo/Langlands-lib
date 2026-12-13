import Langlands.HarmonicAnalysis.UnitConjugation.SliceAverageTestFamily
import Langlands.HarmonicAnalysis.UnitConjugation.CentralQuotientFourierPairing
import Langlands.HarmonicAnalysis.UnitConjugation.PairingHaar
import Langlands.HarmonicAnalysis.Distribution.TestPushforward
import Langlands.HarmonicAnalysis.Distribution.TensorProduct

/-! # Fourier support of a weighted average descended through a subgroup -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory Set _root_.Topology
open scoped _root_.Topology

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem integral_fourier_mul_conj_eq_zero
    {B : Type v} [Ring B] [Algebra F B] [FiniteDimensional F B]
    [TopologicalSpace B] [IsTopologicalRing B] [IsModuleTopology F B]
    [MeasurableSpace B] [BorelSpace B]
    (ψ : UnitaryAdditiveCharacter F) (L : LinearMap.BilinForm F B) (hL : IsInvariantPairing L)
    (ν : AdditiveHaarMeasure B) (m : Bˣ) (b f : SchwartzBruhat B)
    (hf : ∀ x ∈ closure (conjugationSaturation
      (support (pairingFourierSB ψ hL.isSymm hL.nondegenerate ν b : B → ℂ))), f x = 0) :
    (∫ y, pairingFourierSB ψ hL.isSymm hL.nondegenerate ν f y *
      b (conjugationHomeomorph m y) ∂ν.measure) = 0 := by
  let e := conjugationHomeomorph (m⁻¹ : Bˣ)
  let q : Bˣ ⧸ Subgroup.center Bˣ := QuotientGroup.mk (m⁻¹ : Bˣ)
  let H := pairingFourierSB ψ hL.isSymm hL.nondegenerate ν
  have hm := pairingHaarPreservation L ν.measure hL m⁻¹
  have hPair := centralQuotientFourierPairing F B ψ L hL ν q b f
  have hqAct (y : B) : centralQuotientConjugation F q y = e y :=
    centralQuotientConjugation_mk F m⁻¹ y
  have hqInvAct (y : B) : centralQuotientConjugation F q⁻¹ y = conjugationHomeomorph m y := by
    have hq : q⁻¹ = QuotientGroup.mk m := by
      change (QuotientGroup.mk' _ (m⁻¹ : Bˣ))⁻¹ = QuotientGroup.mk' _ m
      rw [← map_inv, inv_inv]
    rw [hq]
    exact centralQuotientConjugation_mk F m y
  simp_rw [hqAct, hqInvAct] at hPair
  calc
    _ = ∫ y, H f (e y) * b y ∂ν.measure := by
      rw [← hm.integral_comp e.measurableEmbedding
        (fun y => H f y * b (conjugationHomeomorph m y))]
      apply integral_congr_ae
      filter_upwards with y
      change H f (e y) * b (conjugationHomeomorph m (conjugationHomeomorph m⁻¹ y)) =
        H f (e y) * b y
      rw [← conjugationHomeomorph_mul, mul_inv_cancel, conjugationHomeomorph_one]
    _ = ∫ y, f y * H b (conjugationHomeomorph m y) ∂ν.measure := by
      simp_rw [mul_comm (H f (e _))]
      exact hPair
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with y
      change f y * H b (conjugationHomeomorph m y) = 0
      by_cases hy : H b (conjugationHomeomorph m y) = 0
      · rw [hy, mul_zero]
      · have hy' : y ∈ conjugationSaturation (support (H b : B → ℂ)) := by
          refine mem_conjugationSaturation_iff.mpr ⟨m⁻¹, _, hy, ?_⟩
          change conjugationHomeomorph m⁻¹ (conjugationHomeomorph m y) = y
          rw [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
        rw [hf y (subset_closure hy'), zero_mul]

variable {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A] [T2Space A]
  [MeasurableSpace A]
  [LocallyCompactSpace Aˣ] [TotallyDisconnectedSpace Aˣ] [SecondCountableTopology Aˣ]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  (B : Subalgebra F A) [IsTopologicalRing B] [IsModuleTopology F B]
  [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B] [SecondCountableTopology B]
  (U : Set B)

local notation "Ω" => conjugationSaturation (Subtype.val '' U : Set A)
local notation "Q" => (Aˣ ⧸ Subgroup.center Aˣ)

variable [MeasurableSpace (Aˣ ⧸ Subgroup.center Aˣ)]

variable (Γ : Subgroup Aˣ) [LocallyCompactSpace Γ]

/-- The Fourier transform of a volume-descended conjugation average is supported in
the closure of the saturation of a compact set of slice frequencies. -/
def SubgroupSliceAverageFourierSupport (ψ : UnitaryAdditiveCharacter F)
    (L : LinearMap.BilinForm F B) (hL : IsInvariantPairing L) (ν : AdditiveHaarMeasure B)
    (μ : Measure A) (μG : Measure Γ) [μG.IsHaarMeasure]
    (ρ : Measure Q) (W : Q → ℂ) (h : SchwartzBruhat A) : Prop :=
  have := ‹SecondCountableTopology B›;
  have := ‹LocallyCompactSpace B›;
  have := ‹SecondCountableTopology Aˣ›;
  have := ‹TotallyDisconnectedSpace Aˣ›;
  have := ‹LocallyCompactSpace Γ›;
  have := ‹LocallyCompactSpace Aˣ›
  IsClosed (B : Set A) → ∀ hU : IsClopen U, IsClosed Ω →
  IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val) →
  (∀ (m : Bˣ) (y : B), y ∈ U → conjugationHomeomorph m y ∈ U) →
  (∀ (g : Aˣ) (y z : B), y ∈ U → z ∈ U →
    conjugationHomeomorph g y.val = z.val → (g : A) ∈ B) →
  ∀ (P : SchwartzBruhat (Γ × U) →ₗ[ℂ] SchwartzBruhat A),
  SchwartzBruhat.IsTestPushforward (μG.prod (ν.measure.comap Subtype.val)) μ
    (fun p : Γ × U => conjugationHomeomorph p.1.val p.2.val.val) P →
  ∀ (D : Distribution A) (T : Distribution U),
  (∀ f : SchwartzBruhat A, D f =
    ∫ q : Q, ∫ X, f X * (W q * h (centralQuotientConjugation F q X)) ∂μ ∂ρ) →
  D.comp P = Distribution.tensor (Distribution.ofMeasure μG) T →
  ∃ K : Set B, IsCompact K ∧
    distributionFourier ψ hL.isSymm hL.nondegenerate ν
      (T.comp (SchwartzBruhat.restrictClosed hU.isClosed)) ∈
        Distribution.supportedOn (closure (conjugationSaturation K))

set_option maxHeartbeats 600000 in
theorem subgroupSliceAverageFourierSupport (ψ : UnitaryAdditiveCharacter F)
    (L : LinearMap.BilinForm F B) (hL : IsInvariantPairing L) (ν : AdditiveHaarMeasure B)
    (μ : Measure A) (μG : Measure Γ) [μG.IsHaarMeasure]
    (ρ : Measure Q) (W : Q → ℂ) (h : SchwartzBruhat A) :
    SubgroupSliceAverageFourierSupport B U Γ ψ L hL ν μ μG ρ W h := by
  classical
  intro hB hU hΩ hOpen hInv hTransport P hP D T hD hT
  have : SecondCountableTopology Γ := IsEmbedding.subtypeVal.secondCountableTopology
  let ξ := ν.measure.comap (Subtype.val : U → B)
  have : IsFiniteMeasureOnCompacts ξ := IsFiniteMeasureOnCompacts.comap' ν.measure
    continuous_subtype_val hU.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have : SecondCountableTopology U := IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace U := hU.isOpen.locallyCompactSpace
  obtain ⟨V, hVc, hV, hOne, _⟩ := exists_compact_clopen
    (Filter.univ_mem : (univ : Set Γ) ∈ 𝓝 1)
  let a₀ := Hecke.TestFunction.characteristic hV hVc
  have ha₀ : Distribution.ofMeasure μG a₀ ≠ 0 :=
    Distribution.RenardHaar.ofMeasure_characteristic_ne_zero μG hV hVc ⟨1, hOne⟩
  let a : SchwartzBruhat Γ := (Distribution.ofMeasure μG a₀)⁻¹ • a₀
  have ha : Distribution.ofMeasure μG a = 1 := by
    rw [show a = (Distribution.ofMeasure μG a₀)⁻¹ • a₀ from rfl, map_smul,
      smul_eq_mul, inv_mul_cancel₀ ha₀]
  obtain ⟨n, b, hb⟩ := exists_sliceAverageTestFamily B U h hB hU hΩ hOpen hInv hTransport
  let H := pairingFourierSB ψ hL.isSymm hL.nondegenerate ν
  let K := ⋃ i, support (H (b i) : B → ℂ)
  have hK : IsCompact K := isCompact_iUnion fun i => Hecke.TestFunction.isCompact_support (H (b i))
  refine ⟨K, hK, fun f hf => ?_⟩
  let β := SchwartzBruhat.restrictClosed hU.isClosed (H f)
  change T β = 0
  have hTP : D (P (SchwartzBruhat.tensor a β)) = T β := by
    change (D.comp P) (SchwartzBruhat.tensor a β) = T β
    rw [hT, Distribution.tensor_apply_tensor, ha, one_mul]
  have hZero (g : Aˣ) :
      (∫ y : U, β y * h (conjugationHomeomorph g y.val.val) ∂ξ) = 0 := by
    rw [show (∫ y : U, β y * h (conjugationHomeomorph g y.val.val) ∂ξ) =
        ∫ y in U, H f y * h (conjugationHomeomorph g y.val) ∂ν.measure from
      integral_subtype_comap (μ := ν.measure) hU.isOpen.measurableSet
        (fun y : B => H f y * h (conjugationHomeomorph g y.val))]
    obtain ⟨m, c, hc⟩ := hb g
    have hInd : (fun y : B => U.indicator
        (fun z : B => H f z * h (conjugationHomeomorph g z.val)) y) =
        fun y => ∑ i, c i * (H f y * b i (conjugationHomeomorph m y)) := by
      funext y
      have he : U.indicator (fun z : B => H f z * h (conjugationHomeomorph g z.val)) y =
          H f y * U.indicator (fun z : B => h (conjugationHomeomorph g z.val)) y := by
        by_cases hy : y ∈ U
        · rw [indicator_of_mem hy, indicator_of_mem hy]
        · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
      rw [he, hc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hi (i : Fin n) : Integrable (fun y => H f y * b i (conjugationHomeomorph m y)) ν.measure := by
      apply Continuous.integrable_of_hasCompactSupport _ (H f).hasCompactSupport.mul_right
      exact (H f).continuous.mul ((b i).continuous.comp (conjugationHomeomorph m).continuous)
    rw [← integral_indicator hU.isOpen.measurableSet, hInd,
      integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul,
      integral_fourier_mul_conj_eq_zero ψ L hL ν m (b i) f
        (fun y hy => hf y (closure_mono (conjugationSaturation_mono
          (subset_iUnion (fun j => support (H (b j) : B → ℂ)) i)) hy)), mul_zero]
  rw [← hTP, hD]
  apply integral_eq_zero_of_ae
  filter_upwards with q
  induction q using QuotientGroup.induction_on with
  | H g =>
    let k := Hecke.TestFunction.pullback (conjugationHomeomorph g) h
    change (∫ X, P (SchwartzBruhat.tensor a β) X * (W (g : Q) * k X) ∂μ) = 0
    simp_rw [mul_left_comm _ (W (g : Q))]
    rw [integral_const_mul]
    suffices (∫ X, P (SchwartzBruhat.tensor a β) X * k X ∂μ) = 0 by rw [this, mul_zero]
    rw [hP]
    let p : Γ × U → A := fun z => conjugationHomeomorph z.1.val z.2.val.val
    let t := SchwartzBruhat.tensor a β
    have hp : Continuous p :=
      ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)).mul
        (Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_fst))
    have hi : Integrable (fun z => t z * k (p z)) (μG.prod ξ) :=
      (t.continuous.mul (k.continuous.comp hp)).integrable_of_hasCompactSupport
        t.hasCompactSupport.mul_right
    rw [integral_prod _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards with w
    change (∫ y : U, (a w * β y) * h (conjugationHomeomorph g
      (conjugationHomeomorph w.val y.val.val)) ∂ξ) = 0
    simp_rw [mul_assoc, ← conjugationHomeomorph_mul]
    rw [integral_const_mul, hZero, mul_zero]

end Langlands.HarmonicAnalysis.UnitConjugation
