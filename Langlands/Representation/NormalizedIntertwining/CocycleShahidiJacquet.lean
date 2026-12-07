import Langlands.Representation.NormalizedIntertwining.CocycleShahidiSource
import Langlands.Representation.NormalizedIntertwining.CocycleCompactWhittaker
import Langlands.Representation.NormalizedIntertwining.ShahidiBalancedJacquetStatement
import Langlands.Representation.Shahidi.OpenCellThreeBlockFubini
import Langlands.Representation.Whittaker.TwoBlockCellSectionProof
import Langlands.Representation.Whittaker.TwoBlockJacquetFunctionalExtensionProof
import Langlands.Representation.RankinSelberg.LastRowCompactOrbitProof
import Langlands.Representation.RankinSelberg.TwoBlockJacquetConvergenceStatement
import Langlands.Representation.RankinSelberg.NormalizedProductWhittakerTypeProof
import Langlands.Representation.RankinSelberg.TwoBlockDeformationAnalytic
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # A parameter-independent test for the two-block Jacquet functional -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory
open Jacquet.Localization RankinSelberg.TwoBlockDeformation

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance shahidiJacquetTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance shahidiJacquetValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance shahidiJacquetLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance shahidiJacquetT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance shahidiJacquetMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance shahidiJacquetBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

variable (m n : ℕ) (ψ : UnitaryAdditiveCharacter F.Carrier)

local notation "Mat" => Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier

/-- A compactly supported rectangle test integrates to one against the
Jacquet character and has its cell representatives in the maximal compact. -/
theorem exists_normalizedShahidiCellCutoff (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    ∃ Ψ : SchwartzBruhat Mat,
      (∀ X, Ψ X ≠ 0 →
        twoBlockCellPoint F m n X ∈ maximalCompact T₀ (m + 1 + (n + 1))) ∧
      (∫ X, Shahidi.intertwiningJacquetKernel m n ψ X * Ψ X ∂μ) = 1 := by
  let : NonarchimedeanRing F.Carrier := by
    convert! ValuativeRel.nonarchimedeanRing F.Carrier
    exact Valuation.toTopologicalSpace_eq _
  let : SecondCountableTopology F.Carrier := F.canonicalTopologicalData.secondCountableTopology
  let κ := Shahidi.intertwiningJacquetKernel m n ψ
  have hκ : IsLocallyConstant κ := by
    have hcorner : Continuous (fun X : Mat => -(X (Fin.last n) 0)) :=
      (continuous_id.matrix_elem (Fin.last n) (0 : Fin (m + 1))).neg
    have he : κ = fun X : Mat => ψ.complex (-(X (Fin.last n) 0)) :=
      funext (Shahidi.intertwiningJacquetKernel_eq_neg_corner (m := m) (n := n) ψ)
    rw [he]
    exact (isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex).comp_continuous hcorner
  let D : Set Mat := (Shahidi.integralMatrices F (n + 1) (m + 1) : Set Mat) ∩ {X | κ X = 1}
  have hDopen : IsOpen D := (Shahidi.OpenCell.isOpen_integralMatrices F).inter (hκ.isOpen_fiber 1)
  have hDcompact : IsCompact D := by
    have hlat : IsCompact (Shahidi.integralMatrices F (n + 1) (m + 1) : Set Mat) := by
      change IsCompact (Set.univ.pi fun _ : Fin (n + 1) =>
        Set.univ.pi fun _ : Fin (m + 1) => (F.canonicalTopologicalData.Integers : Set F.Carrier))
      exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => F.canonicalTopologicalData.isCompact_integers
    exact hlat.inter_right (isClosed_singleton.preimage hκ.continuous)
  have hDzero : (0 : Mat) ∈ D := by
    refine ⟨zero_mem _, ?_⟩
    change κ 0 = 1
    simp [κ, Shahidi.intertwiningJacquetKernel_eq_neg_corner]
  have hμ : 0 < μ.real D := ENNReal.toReal_pos
    (hDopen.measure_pos μ ⟨0, hDzero⟩).ne'
    hDcompact.measure_lt_top.ne
  let c : ℂ := μ.real D
  let Ψ := c⁻¹ • RankinSelberg.compactOpenIndicator D hDcompact hDopen
  have hΨ (X : Mat) : Ψ X = D.indicator (fun _ => c⁻¹) X := by
    by_cases hX : X ∈ D <;> simp [Ψ, hX, RankinSelberg.coe_compactOpenIndicator]
  refine ⟨Ψ, ?_, ?_⟩
  · intro X hX
    have hXD : X ∈ D := by
      by_contra hn
      exact hX ((hΨ X).trans (Set.indicator_of_notMem hn _))
    exact (Conductor.mem_integralSubgroup F.canonicalTopologicalData.Integers (m + 1 + n)
      (twoBlockCellPoint F m n X)).mp
        (mul_mem (Shahidi.OpenCell.blockWeyl_mem_integralSubgroup F m n)
          (Shahidi.OpenCell.intertwiningUnipotent_mem_integralSubgroup X hXD.1))
  · have he : (fun X => κ X * Ψ X) = D.indicator (fun _ => c⁻¹) := by
      funext X
      rw [hΨ]
      by_cases hX : X ∈ D
      · have hk : κ X = 1 := hX.2
        rw [hk, one_mul]
      · rw [Set.indicator_of_notMem hX, mul_zero]
    change (∫ X, κ X * Ψ X ∂μ) = 1
    rw [he, integral_indicator hDopen.measurableSet, setIntegral_const, Complex.real_smul]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hμ.ne')

variable (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "C" => Shahidi.twoBlocks (m + 1) (n + 1) ha hb
local notation "ρ" => Classification.twoBlockFactors ha hb A B
local notation "Aₛ" => (fun z : ℂ => Langlands.twist
  (F.canonicalTopologicalData.determinantComplexPower (m + 1) (z / 2)) A.representation)
local notation "Bₛ" => (fun z : ℂ => Langlands.twist
  (F.canonicalTopologicalData.determinantComplexPower (n + 1) (-(z / 2))) B.representation)

private theorem exists_apply_eq_one {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0) : ∃ v, ℓ v = 1 := by
  have h : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (LinearMap.ext h)
  obtain ⟨v, hv⟩ := h
  exact ⟨(ℓ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

set_option maxHeartbeats 1500000 in
private def balancedShahidiCellEquiv (z : ℂ) :
    (induced T₀ C ρ (balancedTwoBlockParameter z)).representation.Equiv
      (twoBlockInduced F m n (Aₛ z) (Bₛ z)) := by
  change (induced T₀ C ρ (balancedTwoBlockParameter z)).representation.Equiv
    (F.canonicalTopologicalData.shahidiSource ha hb z A.representation B.representation)
  exact balancedShahidiSourceEquiv T₀ ha hb A B z

private def balancedShahidiCellSection (z : ℂ) (b : induced T₀ C ρ 0) :
    TwoBlockInducedCarrier F m n (Aₛ z) (Bₛ z) :=
  balancedShahidiCellEquiv m n A B z (extendParameterEquiv ρ 0 (balancedTwoBlockParameter z) b)

private def agreesWithCell
    (ℓ₀ : A →ₗ[ℂ] ℂ) (ℓ₁ : B →ₗ[ℂ] ℂ) (μ : Measure Mat) (z : ℂ)
    (L : glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n (Aₛ z) (Bₛ z))) : Prop :=
  ∀ f : twoBlockCellSubmodule F m n (Aₛ z) (Bₛ z),
    L.val f.val =
      ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀ ℓ₁)
        (twoBlockEval F m n (Aₛ z) (Bₛ z) f.val) X ∂μ

set_option maxHeartbeats 1500000 in
private theorem exists_shahidiJacquetFunctional
    (ℓ₀ : glFunctionals ψ m A.representation) (ℓ₁ : glFunctionals ψ n B.representation)
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (z : ℂ) :
    ∃ L : glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n (Aₛ z) (Bₛ z)),
      agreesWithCell m n ψ A B ℓ₀.val ℓ₁.val μ z L := by
  let L₀ := twistFunctional _ _ _
    (RankinSelberg.determinantComplexPower_upperUnipotent F (m + 1) (z / 2))
    A.representation ℓ₀
  let L₁ := twistFunctional _ _ _
    (RankinSelberg.determinantComplexPower_upperUnipotent F (n + 1) (-(z / 2)))
    B.representation ℓ₁
  exact twoBlockJacquetFunctionalExtension p F m n (Aₛ z) (Bₛ z) ψ
    L₀.val L₀.property L₁.val L₁.property μ

private theorem extendParameterEquiv_trans_apply {r : ℕ} {D : BlockShape r}
    (τ : Blocks.{uF, uV} (F := F) F.canonicalTopologicalData D)
    (a b c : Fin D.length → ℂ) (f : induced T₀ D τ a) :
    extendParameterEquiv τ b c (extendParameterEquiv τ a b f) = extendParameterEquiv τ a c f := by
  apply compactRestriction_injective (π := τ) c
  simp only [compactRestriction_extendParameterEquiv]

private theorem extendParameterEquiv_self_apply {r : ℕ} {D : BlockShape r}
    (τ : Blocks.{uF, uV} (F := F) F.canonicalTopologicalData D)
    (a : Fin D.length → ℂ) (f : induced T₀ D τ a) :
    extendParameterEquiv τ a a f = f :=
  compactRestriction_injective (π := τ) a (compactRestriction_extendParameterEquiv a a f)

/-- Transport out of a parameter and back is the identity, on abstract blocks. -/
private theorem extendParameterEquiv_roundTrip_apply {r : ℕ} {D : BlockShape r}
    (τ : Blocks.{uF, uV} (F := F) F.canonicalTopologicalData D)
    (a b : Fin D.length → ℂ) (f : induced T₀ D τ a) :
    extendParameterEquiv τ b a (extendParameterEquiv τ a b f) = f := by
  rw [extendParameterEquiv_trans_apply τ a b a f]
  exact extendParameterEquiv_self_apply τ a f

attribute [local irreducible] balancedTwoBlockParameter

set_option maxHeartbeats 2400000 in
/-- The extensions of the cell Jacquet integrals along Shahidi's parameter
line admit a single normalizing compact section. -/
theorem exists_balancedShahidiJacquet
    (ℓ₀ : glFunctionals ψ m A.representation) (ℓ₁ : glFunctionals ψ n B.representation)
    (hℓ₀ : ℓ₀.val ≠ 0) (hℓ₁ : ℓ₁.val ≠ 0) (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    ∃ J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n (Aₛ z) (Bₛ z)),
      (∀ z : ℂ, agreesWithCell m n ψ A B ℓ₀.val ℓ₁.val μ z (J z)) ∧
      ∃ b : induced T₀ C ρ 0, ∀ z : ℂ,
        (J z).val (balancedShahidiCellSection m n A B z b) = 1 := by
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup (m + 1 + (n + 1))
  choose J hJ using exists_shahidiJacquetFunctional m n ψ A B ℓ₀ ℓ₁ μ
  refine ⟨J, hJ, ?_⟩
  obtain ⟨Ψ, hΨ, hint⟩ := exists_normalizedShahidiCellCutoff m n ψ μ
  obtain ⟨v₀, hv₀⟩ := exists_apply_eq_one ℓ₀.val hℓ₀
  obtain ⟨v₁, hv₁⟩ := exists_apply_eq_one ℓ₁.val hℓ₁
  let v := Shahidi.pairTensor v₀ v₁
  obtain ⟨f₀, hf₀, hres⟩ := twoBlockCellSection p F m n (Aₛ 0) (Bₛ 0)
    ((isSmooth_twist_iff _ A.representation
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (m + 1) (0 / 2))).mpr
        A.isSmooth)
    ((isSmooth_twist_iff _ B.representation
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (n + 1) (-(0 / 2)))).mpr
        B.isSmooth) Ψ v
  let e (z : ℂ) := balancedShahidiCellEquiv m n A B z
  let s (z : ℂ) := balancedTwoBlockParameter z
  let f : induced T₀ C ρ (s 0) := (e 0).symm f₀
  let b : induced T₀ C ρ 0 := extendParameterEquiv ρ (s 0) 0 f
  refine ⟨b, fun z => ?_⟩
  let fz := balancedShahidiCellSection m n A B z b
  let c (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier) : ℂ :=
    iwasawaTwist T₀ C (fun i => s z i - s 0 i) g
  have htransport : extendParameterEquiv ρ 0 (s z) b = extendParameterEquiv ρ (s 0) (s z) f :=
    extendParameterEquiv_trans_apply ρ (s 0) 0 (s z) f
  have he (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :
      twoBlockEval F m n (Aₛ z) (Bₛ z) fz g =
        c g • twoBlockEval F m n (Aₛ 0) (Bₛ 0) f₀ g := by
    have h := balancedShahidiSourceEval_flat T₀ ha hb A B z 0 f g
    have hf : e 0 f = f₀ := (e 0).apply_symm_apply f₀
    change twoBlockEval F m n (Aₛ z) (Bₛ z) (e z (extendParameterEquiv ρ 0 (s z) b)) g = _
    rw [htransport]
    exact h.trans (congrArg (fun w => c g •
      twoBlockEval F m n (Aₛ 0) (Bₛ 0) w g) hf)
  have hresz (X : Mat) : twoBlockRestriction F m n (Aₛ z) (Bₛ z) fz X = Ψ X • v := by
    let g := twoBlockCellPoint F m n X
    change twoBlockEval F m n (Aₛ z) (Bₛ z) fz g = _
    have h0 : twoBlockEval F m n (Aₛ 0) (Bₛ 0) f₀ g = Ψ X • v := hres X
    rw [he, h0]
    change c g • (Ψ X • v) = Ψ X • v
    by_cases hX : Ψ X = 0
    · simp [hX]
    · have hcz : c g = 1 := by
        change (iwasawaTwist T₀ C (fun i => s z i - s 0 i) g : ℂ) = 1
        rw [iwasawaTwist_of_mem _ (hΨ X hX), Units.val_one]
      rw [hcz, one_smul]
  have hfz : fz ∈ twoBlockCellSubmodule F m n (Aₛ z) (Bₛ z) := by
    refine ⟨fun g hg => ?_, ?_⟩
    · apply hf₀.1
      intro hz
      exact hg ((he g).trans ((congrArg (fun w => c g • w) hz).trans (smul_zero (c g))))
    · rw [funext hresz]
      exact Ψ.hasCompactSupport.smul_right (f' := fun _ => v)
  change (J z).val fz = 1
  rw [hJ z ⟨fz, hfz⟩]
  convert hint using 1
  apply integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  change _ * Shahidi.pairFunctional ℓ₀.val ℓ₁.val
    (twoBlockRestriction F m n (Aₛ z) (Bₛ z) fz X) =
      Shahidi.intertwiningJacquetKernel m n ψ X * Ψ X
  rw [hresz, map_smul, Shahidi.pairFunctional_pairTensor, hv₀, hv₁, mul_one, smul_eq_mul, mul_one]

private theorem normalizedProductWhittakerType_shape (t : ℕ) (D : BlockShape (t + 1))
    (d : Fin D.length → ℕ) (hd : ∀ i, D.size i = d i + 1)
    {V : Fin D.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (V i))
    (hσ : ∀ i, RankinSelberg.IsOfWhittakerType (d i) (standardCharacter ψ (d i)) (hd i ▸ σ i)) :
    RankinSelberg.IsOfWhittakerType t (standardCharacter ψ t)
      (F.canonicalNormalizedProductInduced D σ) := by
  cases D with
  | mk k size hpos hsum =>
    dsimp only at d hd V σ hσ ⊢
    have hs : size = fun i => d i + 1 := funext hd
    subst size
    exact RankinSelberg.normalizedProductWhittakerType p F ψ t k d hsum σ hσ

set_option maxHeartbeats 900000 in
private theorem shahidiCellInduced_whittakerType
    (hA : RankinSelberg.IsOfWhittakerType m (standardCharacter ψ m) A.representation)
    (hB : RankinSelberg.IsOfWhittakerType n (standardCharacter ψ n) B.representation)
    (z : ℂ) : RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n (Aₛ z) (Bₛ z)) := by
  let d : Fin 2 → ℕ := ![m, n]
  have hd (i : Fin 2) : BlockShape.size C i = d i + 1 := by
    fin_cases i <;> rfl
  apply normalizedProductWhittakerType_shape ψ (m + 1 + n) C d hd
    (Shahidi.pairFamily (Aₛ z) (Bₛ z))
  intro i
  fin_cases i
  · exact (RankinSelberg.isOfWhittakerType_twist_iff (standardCharacter ψ m) _ A.representation
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (m + 1) (z / 2))
      (RankinSelberg.determinantComplexPower_upperUnipotent F (m + 1) (z / 2))).mpr hA
  · exact (RankinSelberg.isOfWhittakerType_twist_iff (standardCharacter ψ n) _ B.representation
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (n + 1) (-(z / 2)))
      (RankinSelberg.determinantComplexPower_upperUnipotent F (n + 1) (-(z / 2)))).mpr hB

set_option maxHeartbeats 2200000 in
/-- The two-block Jacquet integrals admit extensions to the induced fibers
whose evaluations on every fixed compact section are entire. -/
theorem exists_analyticBalancedShahidiJacquet
    (hA : RankinSelberg.IsOfWhittakerType m (standardCharacter ψ m) A.representation)
    (hB : RankinSelberg.IsOfWhittakerType n (standardCharacter ψ n) B.representation)
    (ℓ₀ : glFunctionals ψ m A.representation) (ℓ₁ : glFunctionals ψ n B.representation)
    (hℓ₀ : ℓ₀.val ≠ 0) (hℓ₁ : ℓ₁.val ≠ 0) (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    ∃ J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n (Aₛ z) (Bₛ z)),
      (∀ z : ℂ, agreesWithCell m n ψ A B ℓ₀.val ℓ₁.val μ z (J z)) ∧
      (∀ (v : induced T₀ C ρ 0) (z : ℂ),
        AnalyticAt ℂ (fun y => (J y).val (balancedShahidiCellSection m n A B y v)) z) ∧
      ∃ b : induced T₀ C ρ 0, ∀ z : ℂ,
        (J z).val (balancedShahidiCellSection m n A B z b) = 1 := by
  have h := exists_balancedShahidiJacquet (F := F) m n ψ A B ℓ₀ ℓ₁ hℓ₀ hℓ₁ μ
  obtain ⟨J, hJ, ⟨b, hb'⟩⟩ := h
  refine ⟨J, hJ, ?_, b, hb'⟩
  let r := m + 1 + (n + 1)
  let U := upperUnipotent r F.Carrier
  let θ := standardCharacter ψ (m + 1 + n)
  let := F.canonicalTopologicalData.upperUnipotentNonarchimedean r
  have hθ : IsOpen (θ.ker : Set U) := isOpen_ker_of_continuous_complex_character θ
    (standardCharacterContinuous ψ (m + 1 + n)).continuous
  let s := balancedTwoBlockParameter
  have hs (z : ℂ) : AnalyticAt ℂ s z := by
    let l : ℂ →L[ℂ] (Unit → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
    have he : s = ⇑(balancedTwoBlockParameterCLM.comp l) := by
      funext y
      exact (balancedTwoBlockParameterCLM_apply (l y)).symm
    rw [he]
    exact (balancedTwoBlockParameterCLM.comp l).analyticAt z
  let E (z : ℂ) := functionalsCongr (N := U) (θ := θ) (balancedShahidiCellEquiv m n A B z)
  let L (z : ℂ) : functionals U θ (induced T₀ C ρ (s z)).representation := (E z).symm (J z)
  have hLb (z : ℂ) : (L z).val (extendParameterEquiv ρ 0 (s z) b) = 1 := hb' z
  have hL (z : ℂ) : LinearMap.ker (L z).val ≤ relations (induced T₀ C ρ (s z)).representation U θ := by
    obtain ⟨e⟩ := (shahidiCellInduced_whittakerType (F := F) m n ψ A B hA hB z).2.2
    refine functionalKernel_le_relations _ ((E z).trans e) (L z) ?_
    intro hn
    have h := hLb z
    rw [hn, LinearMap.zero_apply] at h
    exact zero_ne_one h
  exact analyticAt_flatWhittaker ρ hθ (unipotentExhaustion F r) (isCompact_unipotentExhaustion F r)
    (monotone_unipotentExhaustion F r) (exists_mem_unipotentExhaustion F r) s hs L hL b hLb

set_option maxHeartbeats 1500000 in
private theorem balancedShahidiCellSection_isFlat (b : induced T₀ C ρ 0) :
    IsFlatShahidiSourceFamily m n A.representation B.representation
      (fun z => balancedShahidiCellSection m n A B z b) := by
  intro z k
  let e (z : ℂ) := balancedShahidiSourceEquiv T₀ ha hb A B z
  let s := balancedTwoBlockParameter
  let f := extendParameterEquiv ρ 0 (s 0) b
  have hext := extendParameterEquiv_trans_apply ρ 0 (s 0) (s z) b
  change F.canonicalTopologicalData.shahidiSourceEval ha hb z A.representation B.representation
      (e z (extendParameterEquiv ρ 0 (s z) b)) k.val =
    F.canonicalTopologicalData.shahidiSourceEval ha hb 0 A.representation B.representation
      (e 0 f) k.val
  rw [← hext]
  have h := balancedShahidiSourceEval_flat T₀ ha hb A B z 0 f k.val
  rwa [iwasawaTwist_of_mem _ k.property, Units.val_one, one_smul] at h

set_option maxHeartbeats 1300000 in
private theorem shahidiSource_eval_injective (z : ℂ)
    {f g : F.canonicalTopologicalData.ShahidiSourceSpace ha hb z A.representation B.representation}
    (h : ∀ k : maximalCompact T₀ (m + 1 + (n + 1)),
      F.canonicalTopologicalData.shahidiSourceEval ha hb z A.representation B.representation f k.val =
        F.canonicalTopologicalData.shahidiSourceEval ha hb z A.representation B.representation g k.val) :
    f = g := by
  let e := balancedShahidiSourceEquiv T₀ ha hb A B z
  apply e.symm.injective
  apply compactRestriction_injective (π := ρ) (balancedTwoBlockParameter z)
  funext k
  apply (balancedShahidiSourceTensorEquiv T₀ ha hb A B z).injective
  have hf := balancedShahidiSourceEquiv_eval T₀ ha hb A B z (e.symm f) k.val
  have hg := balancedShahidiSourceEquiv_eval T₀ ha hb A B z (e.symm g) k.val
  change _ = _ at hf hg
  rw [e.apply_symm_apply f] at hf
  rw [e.apply_symm_apply g] at hg
  exact hf.symm.trans ((h k).trans hg)

set_option maxHeartbeats 1700000 in
private theorem exists_balancedShahidiCellSection_of_flat
    (f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace ha hb z
      A.representation B.representation)
    (hf : IsFlatShahidiSourceFamily m n A.representation B.representation f) :
    ∃ b : induced T₀ C ρ 0, ∀ z : ℂ, f z = balancedShahidiCellSection m n A B z b := by
  let e := balancedShahidiSourceEquiv T₀ ha hb A B 0
  let f₀ := e.symm (f 0)
  let b := extendParameterEquiv ρ (balancedTwoBlockParameter 0) 0 f₀
  have h0 : (balancedShahidiCellSection m n A B 0 b :
      F.canonicalTopologicalData.ShahidiSourceSpace ha hb 0 A.representation B.representation) =
        f 0 := by
    have hr := extendParameterEquiv_roundTrip_apply (F := F) ρ (balancedTwoBlockParameter 0) 0 f₀
    change e (extendParameterEquiv ρ 0 (balancedTwoBlockParameter 0) b) = f 0
    exact (congrArg e hr).trans (e.apply_symm_apply (f 0))
  refine ⟨b, fun z => shahidiSource_eval_injective m n A B z fun k => ?_⟩
  have hb' := balancedShahidiCellSection_isFlat (F := F) m n A B b z k
  exact (hf z k).trans ((congrArg (fun w =>
    F.canonicalTopologicalData.shahidiSourceEval ha hb 0 A.representation B.representation
      w k.val) h0).symm.trans hb'.symm)

set_option maxHeartbeats 1000000 in
private theorem analyticAt_of_isFlatShahidiSourceFamily
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n (Aₛ z) (Bₛ z)))
    (hAn : ∀ (v : induced T₀ C ρ 0) (z : ℂ),
      AnalyticAt ℂ (fun y => (J y).val (balancedShahidiCellSection m n A B y v)) z)
    (f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace ha hb z
      A.representation B.representation)
    (hf : IsFlatShahidiSourceFamily m n A.representation B.representation f) (z : ℂ) :
    AnalyticAt ℂ (fun y => (J y).val (f y)) z := by
  obtain ⟨v, hv⟩ := exists_balancedShahidiCellSection_of_flat (F := F) m n A B f hf
  exact (hAn v z).congr (Filter.Eventually.of_forall fun y => congrArg (J y).val (hv y).symm)

set_option maxHeartbeats 1800000 in
private theorem balancedShahidiJacquetAnalytic_core
    (hA : RankinSelberg.IsOfWhittakerType m (standardCharacter ψ m) A.representation)
    (hB : RankinSelberg.IsOfWhittakerType n (standardCharacter ψ n) B.representation)
    (ℓ₀ : glFunctionals ψ m A.representation) (ℓ₁ : glFunctionals ψ n B.representation)
    (hℓ₀ : ℓ₀.val ≠ 0) (hℓ₁ : ℓ₁.val ≠ 0) (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    ∃ J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
        (F.canonicalTopologicalData.shahidiSource ha hb z A.representation B.representation),
      (∀ (z : ℂ) (f : twoBlockCellSubmodule F m n
          (F.canonicalTopologicalData.shahidiTwistedPair z A.representation B.representation 0)
          (F.canonicalTopologicalData.shahidiTwistedPair z A.representation B.representation 1)),
        (J z).val f.val =
          ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀.val ℓ₁.val)
            (twoBlockEval F m n
              (F.canonicalTopologicalData.shahidiTwistedPair z A.representation B.representation 0)
              (F.canonicalTopologicalData.shahidiTwistedPair z A.representation B.representation 1)
              f.val) X ∂μ) ∧
      (∀ f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace ha hb z
          A.representation B.representation,
        IsFlatShahidiSourceFamily m n A.representation B.representation f →
        ∀ z, AnalyticAt ℂ (fun y => (J y).val (f y)) z) ∧
      ∃ f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace ha hb z
          A.representation B.representation,
        IsFlatShahidiSourceFamily m n A.representation B.representation f ∧
          ∀ z, (J z).val (f z) = 1 := by
  have h := exists_analyticBalancedShahidiJacquet (F := F) m n ψ A B hA hB ℓ₀ ℓ₁ hℓ₀ hℓ₁ μ
  exact h.elim fun J hJ => ⟨J, hJ.1,
    analyticAt_of_isFlatShahidiSourceFamily (F := F) m n ψ A B J hJ.2.1,
    hJ.2.2.elim fun b hb' => ⟨fun z => balancedShahidiCellSection m n A B z b,
      balancedShahidiCellSection_isFlat (F := F) m n A B b, hb'⟩⟩

set_option maxHeartbeats 1000000 in
/-- The cell-normalized analytic Jacquet family, stated using the intrinsic
flatness condition on the maximal compact subgroup. -/
theorem balancedShahidiJacquetAnalytic : BalancedShahidiJacquetAnalyticStatement.{uF, uV} := by
  intro p _ F m n T A B ψ hA hB ℓ₀ ℓ₁ hℓ₀ hℓ₁ μ _ a b σ
  exact balancedShahidiJacquetAnalytic_core (F := F) m n ψ A B hA hB ℓ₀ ℓ₁ hℓ₀ hℓ₁ μ

end Langlands.NormalizedIntertwining
