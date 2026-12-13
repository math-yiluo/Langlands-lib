import Langlands.Representation.Shahidi.AdjacentKirillovReplacement
import Langlands.Representation.Shahidi.RectangularExchangeScalarSlice

/-! # The adjacent-rank exchange on the stabilized integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped TensorProduct

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "r" => m + 1
local notation "b" => (1 + m) + 1
local notation "hr" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos (1 + m)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "G₂" => GeneralLinear ((m + 1) + ((1 + m) + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (1 + (m + 1))) F.Carrier
local notation "IMat" => Matrix (Fin ((1 + m) + 1)) (Fin (m + 1)) F.Carrier
local notation "w" => blockWeyl r b F.Carrier

private local instance matrixSecondCountable (i j : ℕ) : SecondCountableTopology (Matrix (Fin i) (Fin j) F.Carrier) :=
  inferInstanceAs (SecondCountableTopology (Fin i → Fin j → F.Carrier))
private local instance matrixBorel (i j : ℕ) : BorelSpace (Matrix (Fin i) (Fin j) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin i → Fin j → F.Carrier))

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear ((1 + m) + 1) F.Carrier) V₂)
  (s : ℂ)

local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hb s π₁ π₂
open Whittaker
open scoped Pointwise
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "BMat" => Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier
local notation "L" => adjacentExchangeColumnProduct F m

private local instance glTopologicalGroup : IsTopologicalGroup (GeneralLinear (m + 1) F.Carrier) :=
  (T).generalLinearTopologicalGroup (m + 1)

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

open RankinSelberg

variable (μ : AdditiveHaarMeasure F.Carrier)

local notation "μX" => rectangularMeasure μ r 1
local notation "μB" => rectangularMeasure μ r r
local notation "μJ" => rectangularMeasure μ r (1 + (m + 1))
local notation "μI" => rectangularMeasure μ b r
local notation "η" => rectangularExchangePivotHaar F m μ
local notation "ρ" => pairRepresentation hr hb π₁ π₂
local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)

private local instance glMeasurable : MeasurableSpace (GeneralLinear (m + 1) F.Carrier) := borel _
private local instance glBorel : BorelSpace (GeneralLinear (m + 1) F.Carrier) := ⟨rfl⟩

set_option maxHeartbeats 2600000 in
/-- Split the product truncation into its first column and its square tail. -/
theorem adjacentExchangeColumnProduct_integral (P : OpenAddSubgroup XMat) (B : OpenAddSubgroup BMat)
    (hP : IsCompact (P : Set XMat)) (hB : IsCompact (B : Set BMat))
    (a : Mat → ℂ) (ha : Continuous a) :
    (∫ Y in (L P B : Set Mat), a Y ∂μJ) =
      ∫ X in (P : Set XMat), ∫ Z in (B : Set BMat), a (exchangeJoinColumns X Z) ∂μB ∂μX := by
  let e : XMat × BMat ≃ᵐ Mat := exchangeJoinColumnsEquiv
  have he : MeasurePreserving e ((μX).prod μB) μJ := measurePreserving_exchangeJoinColumnsEquiv μ
  let S := (P : Set XMat) ×ˢ (B : Set BMat)
  have heq : ((L P B : Set Mat).indicator a) ∘ e = S.indicator (a ∘ e) := by
    funext z
    rcases z with ⟨X,Z⟩
    have hz : e (X,Z) ∈ (L P B : Set Mat) ↔ (X,Z) ∈ S := by
      change exchangeJoinColumnsEquiv (X,Z) ∈ L P B ↔ X ∈ P ∧ Z ∈ B
      rw [exchangeJoinColumnsEquiv_apply, mem_adjacentExchangeColumnProduct,
        exchangeColumnHead_join, exchangeColumnTail_join]
    by_cases h : (X,Z) ∈ S
    · rw [Function.comp_apply, Set.indicator_of_mem (hz.mpr h), Set.indicator_of_mem h]; rfl
    · rw [Function.comp_apply, Set.indicator_of_notMem (mt hz.mp h), Set.indicator_of_notMem h]
  have hc : Continuous (a ∘ e) := by
    have he' : (e : XMat × BMat → Mat) = fun z => exchangeJoinColumns z.1 z.2 := by
      funext ⟨X,Z⟩
      exact exchangeJoinColumnsEquiv_apply X Z
    rw [he']
    exact ha.comp continuous_joinExchangeColumns
  have hi := hc.continuousOn.integrableOn_compact (μ := (μX).prod μB) (hP.prod hB)
  rw [← integral_indicator (L P B).isOpen.measurableSet, ← he.integral_comp',
    show (fun z => (L P B : Set Mat).indicator a (e z)) = S.indicator (a ∘ e) from heq,
    integral_indicator (P.isOpen.measurableSet.prod B.isOpen.measurableSet), setIntegral_prod _ hi]
  simp only [Function.comp_apply, e, exchangeJoinColumnsEquiv_apply]

set_option maxHeartbeats 3000000 in
/-- Continuity of the scalar swapped integrand follows from smooth induction
and uniqueness of the weak intertwining integral. -/
theorem continuous_adjacentSwappedJacquetIntegrand (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (f : (T).ShahidiSourceSpace hr hb s π₁ π₂) (A : G₂ → V)
    (hA : HasIntertwiningIntegral r b ρ μI (E f) A) (l : V →ₗ[ℂ] ℂ) :
    Continuous (swappedJacquetIntegrand m (1 + m) ψ l A) := by
  let f' : (T).shahidiSourceDomain hr hb s π₁ π₂ μI :=
    ⟨f, mem_intertwiningDomain.mpr ⟨A, hA⟩⟩
  let hμ := (T).isModulusScaling_padic hr hb μI
  let A' := (T).shahidiIntertwining hr hb s π₁ π₂ hμ hπ₁ hπ₂ f'
  let ev := (T).shahidiTargetEval hr hb s π₁ π₂ A'
  have hA' : HasIntertwiningIntegral r b ρ μI (E f) (fun g => pairFlip.symm (ev g)) :=
    (T).hasIntegral_shahidiIntertwining hr hb s hμ hπ₁ hπ₂ f'
  let D := twoBlocks r b hr hb
  let := (T).leviTopologicalGroup D
  let := (T).generalLinearTopologicalGroup (r + b)
  have hloc : IsLocallyConstant ev := Induction.eval_isLocallyConstant _ _ A'
  have hloc' : IsLocallyConstant A := by
    rw [hA.unique ((T).leviCompactOpenCofinal D) (isSmooth_pairRepresentation hr hb hπ₁ hπ₂) hA']
    exact hloc.comp _
  exact (continuous_upperJacquetKernel m (1 + m) ψ).mul
    ((hloc'.comp l).continuous.comp (continuous_const.mul (continuous_upper r b F.Carrier)))

/-- The remaining first-column integral with its corner character. -/
def adjacentExchangeColumnIntegral (ℓ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (v₁ : V₁) (v₂ : V₂) (P : OpenAddSubgroup XMat) : ℂ :=
  ∫ X in (P : Set XMat), ψ.complex (-(X (Fin.last m) 0)) *
    (∫ g, rectangularExchangeMellinKernel F m 0 π₁ π₂ ℓ ℓ₂ v₁ v₂ s g X ∂η) ∂μX

variable (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ (1 + m) π₂)
  [MeasurableSpace (KirillovQuotient m F.Carrier)] [BorelSpace (KirillovQuotient m F.Carrier)]
  (ν : Measure (KirillovQuotient m F.Carrier)) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]

set_option maxHeartbeats 6700000 in
set_option maxRecDepth 3900 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The stabilized swapped value for an open-cell seed reduces to one
column integral on arbitrarily large compact open column subgroups. -/
theorem exists_adjacentExchangeColumnIntegral
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hcusp : IsSupercuspidal π₁) (hirr : π₁.IsIrreducible) (hℓ₁ : ℓ₁.val ≠ 0)
    (β : InvariantPositiveForm π₁) (hβ : IsStandardKirillovPairingNormalized F m π₁ ψ ℓ₁ β ν)
    (v₁ : V₁) (v₂ : V₂)
    (hW : HasWhittakerCompactScalarCover F (1 + m) (fun g => ℓ₂.val (π₂ g v₂)))
    (f : (T).ShahidiSourceSpace hr hb s π₁ π₂) (φ : SchwartzBruhat IMat)
    (hf : IsRectangularExchangeSeed F m 0 π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (A : G₂ → V) (hA : HasIntertwiningIntegral r b ρ μI (E f) A)
    (y : ℂ) (hy : HasLeviSwappedJacquetIntegral m (1 + m) ψ (pairFunctional ℓ₁.val ℓ₂.val) μJ A y) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      ∃ t : V₁, IsAdjacentKirillovTest F m π₁ ψ ℓ₁ ν j v₁ t ∧
        ∀ C : Set XMat, IsCompact C →
          ∃ P : OpenAddSubgroup XMat, IsCompact (P : Set XMat) ∧ C ⊆ (P : Set XMat) ∧
            y = (ω₁ (-1) : ℂ) *
              adjacentExchangeColumnIntegral F m π₁ π₂ s ψ μ (β.toSmoothDual hπ₁ t).val ℓ₂.val v₁ v₂ P *
              ∫ Z, rectangularExchangePhasedCutoff F m 0 ψ φ Z ∂μI := by
  obtain ⟨j₀, hj₀, ht⟩ := exists_adjacentKirillovReplacement F m π₁ π₂ s ψ ℓ₁ ν μI μJ
    hπ₁ hπ₂ hcusp hirr hℓ₁ β hβ v₁ ℓ₂.val f A hA y hy
  refine ⟨j₀, hj₀, ?_⟩
  intro j hj
  obtain ⟨t, htest, hP⟩ := ht j hj
  refine ⟨t, htest, ?_⟩
  intro C hC
  obtain ⟨P, hPc, hCP, hB⟩ := hP C hC
  let l := β.toSmoothDual hπ₁ t
  let a := swappedJacquetIntegrand m (1 + m) ψ (pairFunctional l.val ℓ₂.val) A
  obtain ⟨D, hD, hX⟩ := exists_rectangularExchange_scalarIntegral_on F m 0 π₁ π₂ v₁ v₂ ψ μ s ℓ₂ l
    hπ₁ hπ₂ hcusp hirr hW f φ hf ω₁ hω A hA _ hPc
  obtain ⟨B, hBc, hDB, he⟩ := hB D hD
  have ha : Continuous a := continuous_adjacentSwappedJacquetIntegrand F m π₁ π₂ s ψ μ hπ₁ hπ₂ f A hA _
  refine ⟨P, hPc, hCP, he.trans ((adjacentExchangeColumnProduct_integral F m μ P B hPc hBc a ha).trans ?_)⟩
  unfold adjacentExchangeColumnIntegral
  rw [← integral_const_mul (ω₁ (-1) : ℂ), ← integral_mul_const]
  apply setIntegral_congr_fun hPc.measurableSet
  intro X hx
  have hcorner (Z : BMat) : (exchangeJoinColumns X Z) (Fin.last m) 0 = X (Fin.last m) 0 :=
    exchangeJoinColumns_left X Z (Fin.last m) 0
  simp only [a, swappedJacquetIntegrand_apply, upperJacquetKernel_eq_neg_corner, hcorner]
  rw [integral_const_mul, mul_left_comm (ω₁ (-1) : ℂ), mul_assoc (ψ.complex _)]
  exact congrArg (fun z : ℂ => ψ.complex (-(X (Fin.last m) 0)) * z) (hX X hx B hDB)

end Langlands.Shahidi
