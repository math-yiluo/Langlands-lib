import Langlands.HarmonicAnalysis.CharacterTransport
import Langlands.Representation.Hecke.TestFunction
import Langlands.Representation.Shahidi.EqualRankAdditiveKernel
import Langlands.Representation.Shahidi.EqualRankLowerCellConvergence
import Langlands.Representation.Shahidi.EqualRankTruncatedConvolution
import Langlands.Representation.Shahidi.LeviJacquetIntegral
import Langlands.Representation.Shahidi.LocalCoefficientGammaStatement

/-! # The finite Jacquet truncation of the equal-rank exchange integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV u

section Additive

variable {X : Type u} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]

/-- Reflection gives the Fourier product with the opposite character on the kernel. -/
theorem integral_truncatedTranslateProduct (μ : Measure X) [SFinite μ]
    [μ.IsAddRightInvariant] [μ.IsNegInvariant] (ψ : UnitaryAdditiveCharacter X)
    (L : AddSubgroup X) (hL : MeasurableSet (L : Set X)) (κ φ : X → ℂ)
    (hκ : IntegrableOn κ (L : Set X) μ) (hφ : IntegrableOn φ (L : Set X) μ)
    (hφL : ∀ x ∉ (L : Set X), φ x = 0) :
    (∫ y in (L : Set X), ψ.complex (-y) * (∫ x, κ x * φ (y + x) ∂μ) ∂μ) =
      (∫ x in (L : Set X), ψ.complex x * κ x ∂μ) *
        (∫ y in (L : Set X), ψ.complex (-y) * φ y ∂μ) := by
  let κ' (x : X) := κ (-x)
  have hmp := Measure.measurePreserving_neg μ
  have hme := (Homeomorph.neg X).measurableEmbedding
  have hpre : (fun x : X => -x) ⁻¹' (L : Set X) = L := by
    ext x
    exact L.neg_mem_iff
  have hκ' : IntegrableOn κ' (L : Set X) μ := by
    have h := (hmp.integrableOn_comp_preimage hme).2 hκ
    rw [hpre] at h
    exact h
  have hconv (y : X) (hy : y ∈ (L : Set X)) :
      (∫ x, κ x * φ (y + x) ∂μ) = truncatedAdditiveConvolution μ L κ' φ y := by
    rw [← integral_neg_eq_self (fun x => κ x * φ (y + x)) μ,
      truncatedAdditiveConvolution, ← integral_indicator hL]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ (L : Set X)
    · rw [Set.indicator_of_mem hx, sub_eq_add_neg]
    · rw [Set.indicator_of_notMem hx, hφL (y + -x) ?_, mul_zero]
      intro h
      apply hx
      change x ∈ L
      simpa only [add_sub_cancel_left, neg_neg] using L.neg_mem (L.sub_mem h hy)
  have hsign : (∫ x in (L : Set X), ψ.complex (-x) * κ' x ∂μ) =
      ∫ x in (L : Set X), ψ.complex x * κ x ∂μ := by
    have h := hmp.setIntegral_preimage_emb hme (fun x => ψ.complex x * κ x) (L : Set X)
    rw [hpre] at h
    exact h
  calc
    _ = ∫ y in (L : Set X), ψ.complex (-y) * truncatedAdditiveConvolution μ L κ' φ y ∂μ :=
      setIntegral_congr_fun hL fun y hy => congrArg (ψ.complex (-y) * ·) (hconv y hy)
    _ = _ := by
      rw [integral_truncatedAdditiveConvolution μ ψ L hL κ' φ hκ' hφ, hsign]

end Additive

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear (n + 1) F.Carrier) :=
  borel _
private local instance glBorel (n : ℕ) : BorelSpace (GeneralLinear (n + 1) F.Carrier) := ⟨rfl⟩

local notation "r" => n + 1
local notation "hr" => Nat.succ_pos n
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "G₂" => GeneralLinear ((n + 1) + (n + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier
local notation "w" => blockWeyl r r F.Carrier

/-- The boundary character on the square radical is pulled back from its corner entry. -/
def equalRankCornerCharacter (ψ : UnitaryAdditiveCharacter F.Carrier) :
    UnitaryAdditiveCharacter Mat :=
  ψ.comapSurjective
    { toFun := fun Y : Mat => Y (Fin.last n) 0
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    ((continuous_apply 0).comp (continuous_apply (Fin.last n)))
    (fun x => ⟨fun _ _ => x, rfl⟩)

@[simp]
theorem equalRankCornerCharacter_complex (ψ : UnitaryAdditiveCharacter F.Carrier) (Y : Mat) :
    (equalRankCornerCharacter F n ψ).complex Y = ψ.complex (Y (Fin.last n) 0) := rfl

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (s : ℂ) (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂)

local notation "Λ" => pairFunctional ℓ₁ ℓ₂
local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)
local notation "ρ" => pairRepresentation hr hr π₁ π₂
local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hr s π₁ π₂
local notation "R" => PadicField.TopologicalData.shahidiSource T hr hr s π₁ π₂

set_option maxHeartbeats 1300000 in
/-- The Weyl translate of a lower-cell section gives its Fourier value on the source side. -/
theorem equalRankLowerCell_sourceTruncation
    (μ : Measure Mat) (L : Set Mat) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (φ : Mat → ℂ) (f : (T).ShahidiSourceSpace hr hr s π₁ π₂)
    (hf : IsEqualRankLowerCellSeed F n π₁ π₂ s v₁ v₂ f φ) :
    (∫ Y in L, jacquetIntegrand n n ψ Λ (E (R w⁻¹ f)) Y ∂μ) =
      (ℓ₁ v₁ * ℓ₂ v₂) * ∫ Y in L, (equalRankCornerCharacter F n ψ).complex (-Y) * φ Y ∂μ := by
  have he : E (R w⁻¹ f) = fun g => E f (g * w⁻¹) :=
    funext ((T).shahidiSource_apply hr hr s π₁ π₂ w⁻¹ f)
  rw [he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with Y
  rw [jacquetIntegrand_rightTranslate_inv, intertwiningJacquetKernel_eq_neg_corner,
    hf.1, map_smul, pairFunctional_pairTensor, smul_eq_mul, equalRankCornerCharacter_complex,
    Matrix.neg_apply]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3500 in
/-- The swapped Jacquet truncation is the product of the exchange Fourier
integral on the same truncation and the inverse Fourier value of the cutoff. -/
theorem equalRankLowerCell_targetTruncation
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (ω₁ : F.Carrierˣ →* ℂˣ)
    (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (φ : SchwartzBruhat Mat) (f : (T).ShahidiSourceSpace hr hr s π₁ π₂)
    (hf : IsEqualRankLowerCellSeed F n π₁ π₂ s v₁ v₂ f φ)
    (A : G₂ → V) (hA : HasIntertwiningIntegral r r ρ μ (E (R w⁻¹ f)) A)
    (L : OpenAddSubgroup Mat) (hLc : IsCompact (L : Set Mat))
    (hφL : ∀ Y ∉ (L : Set Mat), φ Y = 0)
    (hI : ∀ Ψ : SchwartzBruhat Mat, Integrable
      (fun g : G => equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g * Ψ g.val)
        (equalRankExchangeHaar F n μ)) :
    (∫ Y in (L : Set Mat), swappedJacquetIntegrand n n ψ Λ A Y ∂μ) =
      (ω₁ (-1) : ℂ) *
        (∫ g in {g : G | g.val ∈ L}, (equalRankCornerCharacter F n ψ).complex g.val *
          equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g ∂equalRankExchangeHaar F n μ) *
        (∫ Y in (L : Set Mat), (equalRankCornerCharacter F n ψ).complex (-Y) * φ Y ∂μ) := by
  let ψM := equalRankCornerCharacter F n ψ
  let k := equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂
  let κ := equalRankExchangeAdditiveKernel F n k
  let A₀ (g : G₂) := A (g * w⁻¹)
  have hw : w⁻¹ = w := inv_eq_of_mul_eq_one_right (blockWeyl_mul_self_equalRanks r)
  have he (g : G₂) : E (R w⁻¹ f) (g * w⁻¹) = E f g := by
    rw [PadicField.TopologicalData.shahidiSource_apply, hw, mul_assoc,
      blockWeyl_mul_self_equalRanks, mul_one]
  have hA₀ : HasIntertwiningIntegral r r ρ μ (E f) A₀ := by
    simpa only [he] using hA.rightTranslate w⁻¹
  have hL := L.isOpen.measurableSet
  have hκ : IntegrableOn κ (L : Set Mat) μ := by
    let b : Mat → ℂ := (L : Set Mat).indicator fun _ => 1
    let B : SchwartzBruhat Mat :=
      ⟨b, (LocallyConstant.indicator 1 ⟨hLc.isClosed, L.isOpen⟩).isLocallyConstant,
        HasCompactSupport.intro hLc fun _ hY => Set.indicator_of_notMem hY _⟩
    have hb := (equalRank_integral_exchangeAdditiveKernel F n μ k B).1.mpr (hI B)
    apply (integrable_indicator_iff hL).mp
    convert hb using 1
    funext Y
    change (L : Set Mat).indicator κ Y = κ Y * b Y
    by_cases hY : Y ∈ (L : Set Mat)
    · simp only [b, Set.indicator_of_mem hY, mul_one]
    · simp only [b, Set.indicator_of_notMem hY, mul_zero]
  have hpoint (Y : Mat) : Λ (A₀ (lower r r F.Carrier Y)) =
      (ω₁ (-1) : ℂ) * ∫ X, κ X * φ (Y + X) ∂μ := by
    let Φ := Hecke.TestFunction.pullback (Homeomorph.addLeft Y) φ
    have hSlice := equalRank_lowerCell_scalarIntegral_of_integrable F n π₁ π₂ ℓ₁ ℓ₂ v₁ v₂
      s hπ₁ hπ₂ μ f φ hf ω₁ hω A₀ hA₀ Y (hI Φ)
    rw [hSlice, (equalRank_integral_exchangeAdditiveKernel F n μ k (fun X => φ (Y + X))).2]
  have hFourier : (∫ X in (L : Set Mat), ψM.complex X * κ X ∂μ) =
      ∫ g in {g : G | g.val ∈ L}, ψM.complex g.val * k g ∂equalRankExchangeHaar F n μ := by
    have hS : MeasurableSet {g : G | g.val ∈ L} :=
      (L.isOpen.preimage Units.continuous_val).measurableSet
    have h := (equalRank_integral_exchangeAdditiveKernel F n μ k
      ((L : Set Mat).indicator ψM.complex)).2
    rw [← integral_indicator hL, ← integral_indicator hS]
    have hleft (X : Mat) : (L : Set Mat).indicator (fun X => ψM.complex X * κ X) X =
        κ X * (L : Set Mat).indicator ψM.complex X := by
      by_cases hX : X ∈ (L : Set Mat)
      · simp only [Set.indicator_of_mem hX, mul_comm]
      · simp only [Set.indicator_of_notMem hX, mul_zero]
    have hright (g : G) : {g : G | g.val ∈ L}.indicator (fun g => ψM.complex g.val * k g) g =
        k g * (L : Set Mat).indicator ψM.complex g.val := by
      by_cases hg : g.val ∈ L
      · simp only [Set.indicator_of_mem hg, Set.indicator_of_mem (show g ∈ {g : G | g.val ∈ L} from hg),
          mul_comm]
      · simp only [Set.indicator_of_notMem hg,
          Set.indicator_of_notMem (show g ∉ {g : G | g.val ∈ L} from hg), mul_zero]
    simp_rw [hleft, hright]
    exact h
  simp_rw [swappedJacquetIntegrand_apply, blockWeyl_inv_mul_upper_equalRanks,
    upperJacquetKernel_eq_neg_corner]
  change (∫ Y in (L : Set Mat), ψM.complex (-Y) * Λ (A₀ (lower r r F.Carrier Y)) ∂μ) = _
  simp_rw [hpoint, mul_left_comm (ψM.complex _) (ω₁ (-1) : ℂ)]
  have hφ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    (μ := μ)
  let : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → F.Carrier))
  let : SigmaCompactSpace Mat :=
    inferInstanceAs (SigmaCompactSpace (Fin r → Fin r → F.Carrier))
  let : LocallyCompactSpace Mat :=
    inferInstanceAs (LocallyCompactSpace (Fin r → Fin r → F.Carrier))
  let : MeasurableAdd₂ Mat := ⟨continuous_add.measurable⟩
  have hconv := integral_truncatedTranslateProduct μ ψM L.toAddSubgroup hL κ φ
    hκ hφ.integrableOn hφL
  have hcoe : (L.toAddSubgroup : Set Mat) = (L : Set Mat) := rfl
  rw [hcoe, hFourier] at hconv
  rw [integral_const_mul, hconv, mul_assoc]

end Langlands.Shahidi
