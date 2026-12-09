import Langlands.HarmonicAnalysis.StableIntegralTransport
import Langlands.Representation.Shahidi.StableJacquetCovariance
import Langlands.Representation.Jacquet.CharacterAverageValue
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiJacquet

/-! # Stabilized two-block Jacquet integrals are values of the extended functional -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory
open Jacquet.Localization RankinSelberg.TwoBlockDeformation

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance stableJacquetTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance stableJacquetValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance stableJacquetLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance stableJacquetT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance stableJacquetMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance stableJacquetBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

variable (m n : ℕ) (ψ : UnitaryAdditiveCharacter F.Carrier)
  {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "Mat" => Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier

/-- On cell vectors the scalar Jacquet integrand is integrable with compact
support, so the stabilized integral is the Bochner integral. -/
theorem twoBlockCell_hasJacquetIntegral
    (ℓ : PiTensorProduct ℂ (Shahidi.pairCarrier V₁ V₂) →ₗ[ℂ] ℂ)
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (f : twoBlockCellSubmodule F m n π₁ π₂) :
    Shahidi.HasJacquetIntegral m n ψ ℓ μ (twoBlockEval F m n π₁ π₂ f.val)
      (∫ X, Shahidi.jacquetIntegrand m n ψ ℓ (twoBlockEval F m n π₁ π₂ f.val) X ∂μ) := by
  have hs : HasCompactSupport
      (Shahidi.jacquetIntegrand m n ψ ℓ (twoBlockEval F m n π₁ π₂ f.val)) :=
    ((hasCompactSupport_twoBlockCellRestriction F m n π₁ π₂ f).comp_left
      (map_zero ℓ)).mul_left (f := Shahidi.intertwiningJacquetKernel m n ψ)
  exact HasStableIntegral.of_hasCompactSupport Shahidi.matrix_exists_compact_openAddSubgroup
    (twoBlockCellJacquetIntegrability p F m n π₁ π₂ ψ ℓ μ f) hs

omit [Fact p.Prime] in
/-- A nonzero linear form takes the value one. -/
private theorem exists_apply_eq_one' {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0) : ∃ v, ℓ v = 1 := by
  have h : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (LinearMap.ext h)
  obtain ⟨v, hv⟩ := h
  exact ⟨(ℓ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

/-- For nonzero factor functionals, some cell vector has scalar Jacquet
integral one. -/
theorem exists_twoBlockCell_integral_eq_one (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (hℓ₁ : ℓ₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0)
    (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    ∃ f : twoBlockCellSubmodule F m n π₁ π₂,
      ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂)
        (twoBlockEval F m n π₁ π₂ f.val) X ∂μ = 1 := by
  obtain ⟨Ψ, -, hint⟩ := exists_normalizedShahidiCellCutoff m n ψ μ
  obtain ⟨v₁, hv₁⟩ := exists_apply_eq_one' ℓ₁ hℓ₁
  obtain ⟨v₂, hv₂⟩ := exists_apply_eq_one' ℓ₂ hℓ₂
  obtain ⟨f, hf, hres⟩ := twoBlockCellSection p F m n π₁ π₂ hπ₁ hπ₂ Ψ
    (Shahidi.pairTensor v₁ v₂)
  refine ⟨⟨f, hf⟩, ?_⟩
  convert hint using 1
  apply integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  change _ * Shahidi.pairFunctional ℓ₁ ℓ₂ (twoBlockRestriction F m n π₁ π₂ f X) =
    Shahidi.intertwiningJacquetKernel m n ψ X * Ψ X
  rw [hres, map_smul, Shahidi.pairFunctional_pairTensor, hv₁, hv₂, mul_one, smul_eq_mul,
    mul_one]

set_option maxHeartbeats 1000000 in
/-- Let `J` be a Whittaker functional on the two-block induction which agrees with
the scalar Jacquet integral on cell vectors. If the Whittaker functionals of the
induction form a line and the factor functionals are nonzero, then every
stabilized scalar Jacquet integral is the value of `J`. -/
theorem hasJacquetIntegral_eq_of_cell (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hW : RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n π₁ π₂))
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (hℓ₁ : ℓ₁ ∈ glFunctionals ψ m π₁)
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (hℓ₂ : ℓ₂ ∈ glFunctionals ψ n π₂) (hℓ₁0 : ℓ₁ ≠ 0) (hℓ₂0 : ℓ₂ ≠ 0)
    (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (J : glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n π₁ π₂))
    (hJ : ∀ f : twoBlockCellSubmodule F m n π₁ π₂, J.val f.val =
      ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂)
        (twoBlockEval F m n π₁ π₂ f.val) X ∂μ)
    {f : TwoBlockInducedCarrier F m n π₁ π₂} {w : ℂ}
    (hf : Shahidi.HasJacquetIntegral m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂) μ
      (twoBlockEval F m n π₁ π₂ f) w) :
    w = J.val f := by
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup (m + 1 + (n + 1))
  let := F.canonicalTopologicalData.upperUnipotentNonarchimedean (m + 1 + (n + 1))
  let r := m + 1 + (n + 1)
  let U := upperUnipotent r F.Carrier
  let θ := standardCharacter ψ (m + 1 + n)
  let ρ := twoBlockInduced F m n π₁ π₂
  let ℓ := Shahidi.pairFunctional ℓ₁ ℓ₂
  have hρ : IsSmooth ρ :=
    F.canonicalTopologicalData.isSmooth_normalizedProductInduced (twoBlockShape m n) (Shahidi.pairFamily π₁ π₂)
  have hθ : IsOpen (θ.ker : Set U) := isOpen_ker_of_continuous_complex_character θ
    (standardCharacterContinuous ψ (m + 1 + n)).continuous
  let H : TwoBlockInducedCarrier F m n π₁ π₂ → ℂ → Prop := fun v z =>
    Shahidi.HasJacquetIntegral m n ψ ℓ μ (twoBlockEval F m n π₁ π₂ v) z
  have hunique : ∀ v z w, H v z → H v w → z = w := fun _ _ _ h h' =>
    HasStableIntegral.unique h h'
  have hadd : ∀ v w z z', H v z → H w z' → H (v + w) (z + z') := by
    intro v w z z' hv hw
    have h := HasStableIntegral.add hv hw
    change HasStableIntegral μ (Shahidi.jacquetIntegrand m n ψ ℓ
      (twoBlockEval F m n π₁ π₂ v + twoBlockEval F m n π₁ π₂ w)) (z + z')
    rwa [map_add]
  have hsmul : ∀ (c : ℂ) v z, H v z → H (c • v) (c * z) := by
    intro c v z hv
    have h := HasStableIntegral.smul hv c
    change HasStableIntegral μ (Shahidi.jacquetIntegrand m n ψ ℓ
      (c • twoBlockEval F m n π₁ π₂ v)) (c * z)
    rwa [map_smul]
  have hcov : ∀ (u : U) v z, H v z → H (ρ u v) (θ u * z) := fun u v z hv =>
    twoBlockHasJacquetIntegral_rightTranslate p F m n π₁ π₂ ψ ℓ₁ hℓ₁ ℓ₂ hℓ₂ μ v u z hv
  let V' := twoBlockCellSubmodule F m n π₁ π₂
  have hV' : ∀ (u : U) v, v ∈ V' → ρ u v ∈ V' := fun u v hv =>
    twoBlockCellUnipotentStability p F m n π₁ π₂ u v hv
  have hV'J : ∀ v ∈ V', H v (J.val v) := by
    intro v hv
    rw [hJ ⟨v, hv⟩]
    exact twoBlockCell_hasJacquetIntegral m n ψ π₁ π₂ ℓ μ ⟨v, hv⟩
  obtain ⟨f₀, hf₀⟩ :=
    exists_twoBlockCell_integral_eq_one m n ψ π₁ π₂ hπ₁ hπ₂ ℓ₁ ℓ₂ hℓ₁0 hℓ₂0 μ
  have hJf₀ : J.val f₀.val = 1 := (hJ f₀).trans hf₀
  have htop : relations ρ U θ ⊔ V' = ⊤ := by
    obtain ⟨e⟩ := hW.2.2
    have hJ0 : J.val ≠ 0 := fun h0 => by
      rw [h0, LinearMap.zero_apply] at hJf₀
      exact zero_ne_one hJf₀
    have hker := functionalKernel_le_relations ρ e J hJ0
    refine eq_top_iff.mpr fun v _ => ?_
    rw [← sub_add_cancel v (J.val v • f₀.val)]
    refine Submodule.add_mem_sup (hker ?_) (V'.smul_mem _ f₀.property)
    rw [LinearMap.mem_ker, map_sub, map_smul, hJf₀, smul_eq_mul, mul_one, sub_self]
  exact eq_of_characterAverage_value hρ hθ (unipotentExhaustion F r)
    (isCompact_unipotentExhaustion F r) (monotone_unipotentExhaustion F r)
    (exists_mem_unipotentExhaustion F r) H hunique hadd hsmul hcov J V' hV' hV'J htop hf

end Langlands.NormalizedIntertwining
