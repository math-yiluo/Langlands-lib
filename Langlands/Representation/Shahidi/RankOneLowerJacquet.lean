import Langlands.Representation.Shahidi.RankOneJacquetGauss
import Langlands.Representation.Shahidi.LocalCoefficientGammaStatement
import Langlands.Representation.Shahidi.LeviJacquetIntegral
import Langlands.Representation.GodementJacquet.TateScalarTransport
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonScalarHaar

/-! # The Jacquet integrals of a rank-one lower-cell section -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet HarmonicAnalysis LocalFactor.PadicAbelian MeasureTheory
  RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "G" => GeneralLinear 1 F.Carrier
local notation "G₂" => GeneralLinear (1 + 1) F.Carrier
local notation "Mat" => Matrix (Fin 1) (Fin 1) F.Carrier
local notation "w" => blockWeyl 1 1 F.Carrier
local notation "h" => Nat.zero_lt_one

/-- In the single matrix coordinate, the additive lattice is a compact
open subgroup of the Jacquet radical. -/
def rankOneJacquetMatrixLattice (d : ℤ) : OpenAddSubgroup Mat where
  toAddSubgroup := ((T).additiveLattice d).comap
    { toFun := fun Y => Y 0 0
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  isOpen' := ((T).isOpen_additiveLattice d).preimage
    (tateMatrixScalarHomeomorph F.Carrier).continuous

theorem rankOneJacquetMatrixLattice_isCompact (d : ℤ) :
    IsCompact (rankOneJacquetMatrixLattice F d : Set Mat) :=
  (tateMatrixScalarHomeomorph F.Carrier).isCompact_preimage.mpr ((T).isCompact_additiveLattice d)

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear 1 F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear 1 F.Carrier) V₂)
  (s : ℂ) (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂)

local notation "Λ" => pairFunctional ℓ₁ ℓ₂
local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)
local notation "ρ" => pairRepresentation h h π₁ π₂
local notation "E" => PadicField.TopologicalData.shahidiSourceEval T h h s π₁ π₂
local notation "R" => PadicField.TopologicalData.shahidiSource T h h s π₁ π₂

set_option maxHeartbeats 1400000 in
/-- On the Weyl-translated source section the truncated Jacquet integral
is the inverse Fourier value of the cutoff over the scalar lattice. -/
theorem rankOneLowerCell_sourceTruncation
    (ν : AdditiveHaarMeasure F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hℓ₁ : ℓ₁ v₁ = 1) (hℓ₂ : ℓ₂ v₂ = 1)
    (φ : F.Carrier → ℂ) (f : (T).ShahidiSourceSpace h h s π₁ π₂)
    (hf : IsEqualRankLowerCellSeed F 0 π₁ π₂ s v₁ v₂ f (fun Y : Mat => φ (Y 0 0))) (d : ℤ) :
    (∫ Y in (rankOneJacquetMatrixLattice F d : Set Mat),
      jacquetIntegrand 0 0 ψ Λ (E (R w⁻¹ f)) Y ∂rectangularMeasure ν 1 1) =
      ∫ y in ((T).additiveLattice d : Set F.Carrier), ψ.complex (-y) * φ y ∂ν.measure := by
  have he : E (R w⁻¹ f) = fun g => E f (g * w⁻¹) := funext ((T).shahidiSource_apply h h s π₁ π₂ w⁻¹ f)
  rw [he]
  simp_rw [jacquetIntegrand_rightTranslate_inv, intertwiningJacquetKernel_eq_neg_corner,
    hf.1, map_smul, pairFunctional_pairTensor, hℓ₁, hℓ₂, smul_eq_mul, mul_one]
  change (∫ Y in (rankOneJacquetMatrixLattice F d : Set Mat),
    ψ.complex (-(Y 0 0)) * φ (Y 0 0) ∂rectangularMeasure ν 1 1) = _
  exact (oneByOneScalarEquiv_measurePreserving ν).setIntegral_preimage_emb
    oneByOneScalarEquiv.measurableEmbedding (fun y => ψ.complex (-y) * φ y)
    ((T).additiveLattice d : Set F.Carrier)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
/-- The weak intertwining integral on the Weyl-translated lower-cell seed
has the expected rank-one Gauss factor in its truncated swapped Jacquet
integral, using the same scalar Haar measure as the source. -/
theorem rankOneLowerCell_targetTruncation
    (ν : AdditiveHaarMeasure F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    {ω₁ ω₂ : F.Carrierˣ →* ℂˣ}
    (hω₁ : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (hω₂ : Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω₂)
    (χ : Quasicharacter F.Carrier) (hχ : ∀ a, χ a = ω₁ a / ω₂ a)
    (hℓ₁ : ℓ₁ v₁ = 1) (hℓ₂ : ℓ₂ v₂ = 1)
    (φ : SchwartzBruhat F.Carrier) (f : (T).ShahidiSourceSpace h h s π₁ π₂)
    (hf : IsEqualRankLowerCellSeed F 0 π₁ π₂ s v₁ v₂ f (fun Y : Mat => φ (Y 0 0)))
    (A : G₂ → V) (hA : HasIntertwiningIntegral 1 1 ρ (rectangularMeasure ν 1 1) (E (R w⁻¹ f)) A)
    (d : ℤ) (ϖ : F.Carrierˣ) (hϖ : (T).ord (ϖ : F.Carrier) = 1)
    (hs : ConvergesAt T ϖ χ s)
    (hφ : ∀ x ∉ ((T).additiveLattice d : Set F.Carrier), φ x = 0) :
    (∫ Y in (rankOneJacquetMatrixLattice F d : Set Mat),
      swappedJacquetIntegrand 0 0 ψ Λ A Y ∂rectangularMeasure ν 1 1) =
      (ω₁ (-1) : ℂ) * rankOneJacquetGauss F ν ψ χ s d *
        (∫ y in ((T).additiveLattice d : Set F.Carrier), ψ.complex (-y) * φ y ∂ν.measure) := by
  let μ := rectangularMeasure ν 1 1
  let A₀ (g : G₂) := A (g * w⁻¹)
  have hw : w⁻¹ = w := inv_eq_of_mul_eq_one_right (blockWeyl_mul_self_equalRanks 1)
  have he (g : G₂) : E (R w⁻¹ f) (g * w⁻¹) = E f g := by
    rw [PadicField.TopologicalData.shahidiSource_apply, hw, mul_assoc,
      blockWeyl_mul_self_equalRanks, mul_one]
  have hA₀ : HasIntertwiningIntegral 1 1 ρ μ (E f) A₀ := by
    simpa only [he] using hA.rightTranslate w⁻¹
  have hv : Λ (pairTensor v₁ v₂) ≠ 0 := by
    rw [pairFunctional_pairTensor, hℓ₁, hℓ₂, one_mul]
    exact one_ne_zero
  let L := rankOnePairSmoothTest F π₁ π₂ hω₁ hω₂ hπ₁ hπ₂ Λ (pairTensor v₁ v₂) hv
  let k := equalRankExchangeMellinKernel F 0 π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂
  let κ := rankOneAdditiveMellinKernel F χ s
  have hpoint (Y : Mat) : Λ (A₀ (lower 1 1 F.Carrier Y)) =
      (ω₁ (-1) : ℂ) * ∫ x, κ x * φ (Y 0 0 + x) ∂ν.measure := by
    have hI := (equalRank_lowerCell_scalarIntegral F 0 π₁ π₂ s v₁ v₂ ℓ₁ ℓ₂ μ f
      (fun Z : Mat => φ (Z 0 0)) hf ω₁ hω₁ A₀ hA₀ L rfl Y).2
    rw [hI]
    congr 1
    have hE := (equalRank_integral_exchangeAdditiveKernel F 0 μ k
      (fun X => φ (Y 0 0 + X 0 0))).2
    change (∫ g : G, k g * φ (Y 0 0 + g.val 0 0) ∂equalRankExchangeHaar F 0 μ) = _
    rw [← hE]
    calc
      _ = ∫ X : Mat, κ (X 0 0) * φ (Y 0 0 + X 0 0) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with X
        change equalRankExchangeAdditiveKernel F 0 k X * φ (Y 0 0 + X 0 0) =
          κ (X 0 0) * φ (Y 0 0 + X 0 0)
        exact congrArg (· * φ (Y 0 0 + X 0 0))
          (equalRankExchangeAdditiveKernel_rankOne F π₁ π₂ hω₁ hω₂ χ hχ s ℓ₁ ℓ₂ v₁ v₂ hℓ₁ hℓ₂ X)
      _ = _ := (oneByOneScalarEquiv_measurePreserving ν).integral_comp
        oneByOneScalarEquiv.measurableEmbedding (fun x => κ x * φ (Y 0 0 + x))
  simp_rw [swappedJacquetIntegrand_apply, blockWeyl_inv_mul_upper_equalRanks,
    upperJacquetKernel_eq_neg_corner]
  change (∫ Y in (rankOneJacquetMatrixLattice F d : Set Mat),
    ψ.complex (-(Y 0 0)) * Λ (A₀ (lower 1 1 F.Carrier Y)) ∂μ) = _
  simp_rw [hpoint, mul_left_comm (ψ.complex _) (ω₁ (-1) : ℂ)]
  rw [integral_const_mul]
  have hM := (oneByOneScalarEquiv_measurePreserving ν).setIntegral_preimage_emb
    oneByOneScalarEquiv.measurableEmbedding
    (fun y => ψ.complex (-y) * (∫ x, κ x * φ (y + x) ∂ν.measure))
    ((T).additiveLattice d : Set F.Carrier)
  change (∫ Y in (rankOneJacquetMatrixLattice F d : Set Mat),
      ψ.complex (-(Y 0 0)) * (∫ x, κ x * φ (Y 0 0 + x) ∂ν.measure) ∂μ) = _ at hM
  rw [hM, rankOneJacquetGauss_mul_cutoff F ν ψ χ s d ϖ hϖ hs φ hφ, mul_assoc]

end Langlands.Shahidi
