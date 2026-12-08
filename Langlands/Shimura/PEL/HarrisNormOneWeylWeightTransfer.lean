import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.PEL.HarrisKottwitzNormOneChart
import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants
import Langlands.Shimura.PEL.HarrisNormOneBallProfile
import Langlands.Shimura.PEL.HarrisPacketRankTwoChart
import Langlands.Shimura.Unitary.HarrisRankTwoWeylHaarComparison
import Langlands.Shimura.Unitary.HarrisUnitaryPlaceReindex

/-! # Weyl weights on the components of the Harris norm-one group -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField MeasureTheory MeasureTheory.Measure
open Langlands.BaseChange
open scoped Classical ENNReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne σ
local notation "U" => normOneUnitary σ

private local instance : Fintype I := Fintype.ofFinite I

/-- A weight in the squared Hilbert–Schmidt height at the distinguished place,
divided by the square root of the product of the absolute Weyl discriminants. -/
def harrisNormOneWeylWeight (W : ℝ → ℝ≥0∞) (g : G₁) : ℝ≥0∞ :=
  W (∑ i, ∑ j, ‖pointMatrices D C g.val d i j‖ ^ 2) /
    ENNReal.ofReal (Real.sqrt (∏ τ : I, ‖weylDiscriminant (pointMatrixUnitAt D C g.val τ)‖))

/-- For a Haar measure on the absolute multiplier-one group, the full integral
of a weighted inverse square root of the discriminant is bounded by twice
the integral on the multiplier-one subgroup. -/
def HarrisNormOneWeylWeightTransferStatement : Prop :=
  ∀ (μ : Measure G₁), μ.IsHaarMeasure → ∀ (W : ℝ → ℝ≥0∞), Measurable W →
    (∫⁻ g, harrisNormOneWeylWeight D C W g ∂μ) ≤
      (∫⁻ g in (U : Set G₁), harrisNormOneWeylWeight D C W g ∂μ) +
      (∫⁻ g in (U : Set G₁), harrisNormOneWeylWeight D C W g ∂μ)

section RankTwo

variable (D₂ : CentralSimpleUnitaryData E F A 2)
  (C₂ : HarrisSignatureCharts D₂.toSecondKindInvolution 2 Φ)

local notation "d₂" => C₂.distinguished
local notation "σ₂" => D₂.rationalInvolution
local notation "G₂" => normOne σ₂
local notation "U₂" => normOneUnitary σ₂

set_option maxHeartbeats 650000 in
private theorem harrisNormOneWeylWeightTransfer_rankTwo (hone : ∀ τ : I, τ = d₂) :
    HarrisNormOneWeylWeightTransferStatement D₂ C₂ := by
  intro μ hμ W hW
  let : μ.IsHaarMeasure := hμ
  let : Module.Finite ℚ A := D₂.finite_rat
  let : SecondCountableTopology G₂ := secondCountableTopology_normOne σ₂
  have hs : MeasurableSet (U₂ : Set G₂) := (isOpen_normOneUnitary σ₂).measurableSet
  let t : G₂ := ⟨HarrisRankTwo.swapPoint D₂ C₂ hone, by
    change (multiplier σ₂ (HarrisRankTwo.swapPoint D₂ C₂ hone)) ^ 2 = 1
    simp⟩
  have ht : (normOneMultiplier σ₂ t : ℝ) = -1 := rfl
  have hpre : (fun g : G₂ => t * g) ⁻¹' (U₂ : Set G₂)ᶜ = U₂ := by
    ext g
    change (¬ normOneMultiplier σ₂ (t * g) = 1) ↔ normOneMultiplier σ₂ g = 1
    simp only [← Units.val_eq_one, _root_.map_mul, Units.val_mul, ht]
    rcases normOneMultiplier_eq_one_or_neg_one σ₂ g with h | h <;> rw [h] <;> norm_num
  have hmap : (μ.restrict U₂).map (fun g => t * g) = μ.restrict (U₂ : Set G₂)ᶜ := by
    have hm := measurePreserving_mul_left μ t
    calc
      _ = (μ.restrict ((fun g => t * g) ⁻¹' (U₂ : Set G₂)ᶜ)).map (fun g => t * g) := by rw [hpre]
      _ = (μ.map (fun g => t * g)).restrict (U₂ : Set G₂)ᶜ :=
        (Measure.restrict_map hm.measurable hs.compl).symm
      _ = _ := by rw [hm.map_eq]
  let f := harrisNormOneWeylWeight D₂ C₂ W
  change (∫⁻ g, f g ∂μ) ≤ (∫⁻ g in (U₂ : Set G₂), f g ∂μ) + ∫⁻ g in (U₂ : Set G₂), f g ∂μ
  conv_lhs => rw [← μ.restrict_add_restrict_compl hs, lintegral_add_measure]
  apply add_le_add_right
  rw [← hmap, (measurableEmbedding_mulLeft t).lintegral_map f]
  rw [← lintegral_subtype_comap hs (fun g : G₂ => f (t * g)), ← lintegral_subtype_comap hs f]
  let : Unique I := ⟨⟨d₂⟩, hone⟩
  let p : I ≃ PUnit.{1} := Equiv.equivPUnit I
  let V := ↥(HarrisUnitaryGroup 2 PUnit (p d₂))
  let e : U₂ ≃ₜ* V := (harrisNormOneUnitaryEquiv D₂ C₂).trans
    (harrisUnitaryPlaceReindex p)
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μU := μ.comap (U₂).subtype
  have hμU : μU.IsHaarMeasure := isHaarMeasure_comap_normOneUnitary σ₂ μ
  let ν := μU.map e
  have hν : ν.IsHaarMeasure := e.isHaarMeasure_map μU
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let M := harrisRankTwoDistinguishedUnit (p d₂)
  let w := harrisRankTwoWeylWeight W
  have hM (g : U₂) : M (e g) = pointMatrixUnitAt D₂ C₂ g.val.val d₂ := by
    apply Units.ext
    change (harrisUnitaryPlaceReindex p (harrisNormOneUnitaryEquiv D₂ C₂ g)).val.val (p d₂) =
      pointMatrices D₂ C₂ g.val.val d₂
    rw [harrisUnitaryPlaceReindex_component, Equiv.symm_apply_apply]
    exact congrArg (fun x => x.val.1.val d₂) (unitaryInclusion_harrisNormOneUnitaryEquiv D₂ C₂ g)
  have htM : pointMatrixUnitAt D₂ C₂ t.val d₂ = harrisRankTwoSwap := by
    apply Units.ext
    change (D₂.realMatrixEquiv C₂ ((D₂.realMatrixEquiv C₂).symm _)) d₂ = _
    rw [(D₂.realMatrixEquiv C₂).apply_symm_apply]
    change HarrisRankTwo.raisingMatrix + HarrisRankTwo.loweringMatrix = !![0, 1; 1, 0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [HarrisRankTwo.raisingMatrix, HarrisRankTwo.loweringMatrix]
  have hmul (g : U₂) : pointMatrixUnitAt D₂ C₂ (t * g.val).val d₂ = harrisRankTwoSwap * M (e g) := by
    rw [hM, ← htM]
    apply Units.ext
    exact congrFun (pointMatrices_mul D₂ C₂ t.val g.val.val) d₂
  have hf (g : G₂) : f g = w (pointMatrixUnitAt D₂ C₂ g.val d₂) := by
    have hprod : (∏ τ : I, ‖weylDiscriminant (pointMatrixUnitAt D₂ C₂ g.val τ)‖) =
        ‖weylDiscriminant (pointMatrixUnitAt D₂ C₂ g.val d₂)‖ := by
      apply Finset.prod_eq_single d₂
      · exact fun τ _ h => (h (hone τ)).elim
      · exact fun h => (h (Finset.mem_univ _)).elim
    simp only [f, w, harrisNormOneWeylWeight, harrisRankTwoWeylWeight, harrisRankTwoHeight,
      pointMatrixUnitAt_val, hprod]
  have hleft (g : U₂) : f (t * g.val) = w (harrisRankTwoSwap * M (e g)) :=
    (hf _).trans (congrArg w (hmul g))
  have hright (g : U₂) : f g.val = w (M (e g)) :=
    (hf _).trans (congrArg w (hM g).symm)
  simp only [hleft, hright]
  change (∫⁻ g : U₂, w (harrisRankTwoSwap * M (e g)) ∂μU) ≤ ∫⁻ g : U₂, w (M (e g)) ∂μU
  rw [← he.lintegral_map (μ := μU) (fun v => w (harrisRankTwoSwap * M v)),
    ← he.lintegral_map (μ := μU) (fun v => w (M v))]
  exact harrisRankTwoWeylHaarComparison ν hν W hW

end RankTwo

theorem harrisNormOneWeylWeightTransfer : HarrisNormOneWeylWeightTransferStatement D C := by
  by_cases hr : 3 ≤ n ∨ ∃ τ : I, τ ≠ d
  · intro μ _ W _
    have htop : (U : Set G₁) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro g
      change normOneMultiplier σ g = 1
      apply Units.val_eq_one.mp
      have hpos := harrisMultiplier_pos D C (Nat.zero_lt_of_lt D.rank_gt_one) hr g.val
      rcases normOneMultiplier_eq_one_or_neg_one σ g with h | h
      · exact h
      · change 0 < (normOneMultiplier σ g : ℝ) at hpos
        linarith
    rw [htop, Measure.restrict_univ]
    exact le_self_add
  have hn : n = 2 := by
    have := D.rank_gt_one
    have hlt : ¬3 ≤ n := fun h => hr (Or.inl h)
    omega
  subst n
  exact harrisNormOneWeylWeightTransfer_rankTwo D C fun τ =>
    by_contradiction fun h => hr (Or.inr ⟨τ, h⟩)

end Langlands.Shimura.KottwitzReal
