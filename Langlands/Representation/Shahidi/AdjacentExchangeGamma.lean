import Langlands.Representation.Shahidi.AdjacentQuotientGamma

/-! # Gamma evaluation on the adjacent exchange seed -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.UniformRankOneTwist

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixBorel : BorelSpace (Matrix (Fin (m + 1)) (Fin 1) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin (m + 1) → Fin 1 → F.Carrier))

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "Q" => LeftUnipotentQuotient m F.Carrier
local notation "abv" => normalizedAbsoluteValue T
open RankinSelberg.InducedTailIntermediate
local notation "N" => upperUnipotent (m + 1) F.Carrier
local notation "G₂" => GeneralLinear (1 + m + 1) F.Carrier
local notation "G₊" => GeneralLinear (m + 1 + 1) F.Carrier
private local instance glTopologicalGroup : IsTopologicalGroup G :=
  (T).generalLinearTopologicalGroup (m + 1)

local notation "G₀" => GeneralLinear m F.Carrier
local notation "Q₀" => LeftQuotient (upperUnipotent m F.Carrier)
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "M" => unipotentQuotientHaar F.Carrier m
local notation "qF" => PadicField.TopologicalData.residueCardinality T

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (1 + m + 1) F.Carrier) V₂)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier)
  (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ (1 + m) π₂)
  (β : InvariantPositiveForm π₁) (hπ₁ : IsAdmissible π₁)
  (hc : ∀ K : OpenSubgroup (GeneralLinear (m + 1) F.Carrier),
    ∃ L : OpenSubgroup (GeneralLinear (m + 1) F.Carrier), IsCompact (L : Set (GeneralLinear (m + 1) F.Carrier)) ∧ L ≤ K)

local notation "dn" => equalRankExchangeUnipotentHaar F μ m
local notation "τ" => smoothContragredient π₁
local notation "ℓ'" => hermitianDualWhittakerFunctional F m π₁ ψ ℓ₁ β hπ₁ hc

set_option maxHeartbeats 1300000 in
/-- The larger Whittaker model is transported from rank `(1+m)+1` to
`(m+1)+1` in the JPSS equation. The smaller model uses the Hermitian dual. -/
def HasAdjacentExchangeGamma (Γ : RationalFunctions) : Prop :=
  ∃ (π : Representation ℂ G₊ V₂) (ℓ : glFunctionals ψ r π),
    (∀ v : V₂, whittakerRankCast ψ (Nat.add_comm 1 m) (coefficientMap π₂ ℓ₂ v) ∈
      (coefficientModel π ℓ).toSubmodule) ∧
    UnequalRankGammaEquation (Nat.lt_succ_self m) qF ψ abv M μ π τ ℓ ℓ' Γ

set_option maxHeartbeats 1800000 in
private theorem modelSign (ω : F.Carrierˣ →* ℂˣ)
    (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω)
    (ζ : ℂˣ) (hz : HasModelMinusOneScalar τ ℓ' ζ) (v : V₁) (hv : ℓ₁.val v ≠ 0) :
    (ζ : ℂ) = (ω (-1) : ℂ) := by
  have hn : GeneralLinear.scalar (-1 : F.Carrierˣ) = (-1 : G) := by
    apply Units.ext
    ext i k
    change Matrix.diagonal (fun _ => (-1 : F.Carrier)) i k = (-(1 : Matrix _ _ F.Carrier)) i k
    by_cases h : i = k <;> simp [h]
  have hs : (ω (-1) : ℂ) ^ 2 = 1 := by
    have h : (-1 : F.Carrierˣ) ^ 2 = 1 := by simp
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : F.Carrierˣ => (ω u : ℂ)) h
  have hstar : starRingEnd ℂ (ω (-1) : ℂ) = (ω (-1) : ℂ) := by
    rcases sq_eq_one_iff.mp hs with h | h <;> rw [h] <;> simp
  let Z := modelMap τ ℓ' (β.toSmoothDual hπ₁.1 v)
  have hw (g : G) : Z.val.val g = starRingEnd ℂ (ℓ₁.val (π₁ g v)) := by
    change (ℓ').val (τ g (β.toSmoothDual hπ₁.1 v)) = _
    rw [← β.toSmoothDual_apply_action, hermitianDualWhittakerFunctional_apply]
  have h := hz Z 1
  change Z.val.val ((-1 : G) * 1) = (ζ : ℂ) * Z.val.val 1 at h
  rw [hw, hw, mul_one, ← hn, hω (-1), map_smul, smul_eq_mul, map_mul, hstar,
    map_one, Module.End.one_apply] at h
  exact (mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hv) h).symm

set_option maxHeartbeats 6300000 in
set_option maxRecDepth 3600 in
/-- One predecessor level threshold works for every spectral parameter.
After choosing the test, a single compact column box suffices. -/
theorem adjacentExchangeColumnIntegral_eq_gamma
    (ν : Measure Q₀) (κ : ℝ) (hn : AdjacentNormalization.{uF, uV} F m ψ μ ν κ)
    (hμ : IsRowSelfDual ψ μ r) (hβ : IsWhittakerPairingNormalized ψ m π₁ β ℓ₁ dn)
    (hπ₂ : IsSmooth π₂) (hcusp : IsSupercuspidal π₁) (hirr : π₁.IsIrreducible)
    (ω : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω)
    (Γ : RationalFunctions) (hΓ : HasAdjacentExchangeGamma F m π₁ π₂ ψ μ ℓ₁ ℓ₂ β hπ₁ hc Γ)
    (v : V₁) (v₂ : V₂) (hv : ℓ₁.val v ≠ 0)
    (hW : HasWhittakerCompactScalarCover F (1 + m) (fun g => ℓ₂.val (π₂ g v₂))) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ t : V₁, IsAdjacentKirillovTest F m π₁ ψ ℓ₁ ν l v t →
      ∃ S : Set XMat, IsCompact S ∧ ∀ P : OpenAddSubgroup XMat, IsCompact (P : Set XMat) →
        S ⊆ (P : Set XMat) → ∀ s : ℂ, Γ.denom.eval (spectralPoint qF (1 - s)) ≠ 0 →
          adjacentExchangeColumnIntegral F m π₁ π₂ s ψ μ (β.toSmoothDual hπ₁.1 t).val ℓ₂.val v v₂ P =
            ℓ₁.val v * ((ω (-1) : ℂ) ^ r *
              (Γ.eval (RingHom.id ℂ) (spectralPoint qF (1 - s)) * ((κ : ℂ) * ℓ₂.val v₂))) := by
  obtain ⟨π, ℓ, hmodel, hfe⟩ := hΓ
  obtain ⟨ζ, hζ, he⟩ := adjacentPhasedQuotient_eq_gamma F m ψ μ π τ ℓ ℓ' Γ hfe ν κ hn hμ
  have hz := modelSign F m π₁ ψ ℓ₁ β hπ₁ hc ω hω ζ hζ v hv
  let W := coefficientMap π₂ ℓ₂ v₂
  obtain ⟨L, hL⟩ := hπ₂ v₂
  have hw (g : G₂) (k : L) : W.val (g * k.val) = W.val g := by
    change ℓ₂.val (π₂ (g * k.val) v₂) = ℓ₂.val (π₂ g v₂)
    rw [map_mul, Module.End.mul_apply, show π₂ k.val v₂ = v₂ from hL k]
  obtain ⟨l₀, _, hl₀⟩ := exists_adjacentForwardLevel F m ψ W L hw
  refine ⟨l₀, ?_⟩
  intro l hl t ht
  let Z := modelMap τ ℓ' (β.toSmoothDual hπ₁.1 t)
  have hw' (g : G) : Z.val.val g = starRingEnd ℂ (ℓ₁.val (π₁ g t)) := by
    change (ℓ').val (τ g (β.toSmoothDual hπ₁.1 t)) = _
    rw [← β.toSmoothDual_apply_action, hermitianDualWhittakerFunctional_apply]
  have htest := IsAdjacentKirillovTest.forward F m ψ Z.val ν π₁ ℓ₁ ht hw'
  obtain ⟨B, hB⟩ := hπ₁.1 t
  have hfix (g : G) (k : B) : Z.val.val (g * k.val) = Z.val.val g := by
    rw [hw', hw', map_mul, Module.End.mul_apply, show π₁ k.val t = t from hB k]
  obtain ⟨j, hj, hj'⟩ := exists_adjacentExchangeFixed F m ψ W Z.val L hw B hfix
  refine ⟨_, show IsCompact (adjacentColumnBox F m ψ j : Set XMat) from
    jacquetMatrixLattice_isCompact F r 1 _, ?_⟩
  intro P hP hS s hs
  let : LocallyCompactSpace N := UpperUnipotent.locallyCompactSpace
  have hh (u : ℂ) := adjacentExchangeColumnIntegral_eq_quotient F m ψ π₁ π₂ μ dn M
    (equalRankExchangeUnipotentHaar_compatible F μ m) ℓ₁ ℓ₂ β hβ hπ₁ hπ₂ hc hcusp hirr u v t v₂ hv hW P
  have hq := he W Z.val (hmodel v₂) Z.property L hw l j (hl₀ l hl) htest hj (hj' j le_rfl)
    (fun u => (hh u).1) P hP hS s hs
  have hone : W.val 1 = ℓ₂.val v₂ := by
    change ℓ₂.val (π₂ 1 v₂) = _
    rw [map_one, Module.End.one_apply]
  rw [hz, hone] at hq
  exact (hh s).2.trans (congrArg (ℓ₁.val v * ·) hq)

local notation "b" => (1 + m) + 1
local notation "hr" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos (1 + m)
local notation "Gsum" => GeneralLinear ((m + 1) + ((1 + m) + 1)) F.Carrier
local notation "IMat" => Matrix (Fin ((1 + m) + 1)) (Fin (m + 1)) F.Carrier
local notation "μJ" => rectangularMeasure μ r (1 + (m + 1))
local notation "μI" => rectangularMeasure μ b r
local notation "ρ" => pairRepresentation hr hb π₁ π₂
local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)

private local instance matrixSecondCountable (i j : ℕ) : SecondCountableTopology (Matrix (Fin i) (Fin j) F.Carrier) :=
  inferInstanceAs (SecondCountableTopology (Fin i → Fin j → F.Carrier))
private local instance matrixBorelAll (i j : ℕ) : BorelSpace (Matrix (Fin i) (Fin j) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin i → Fin j → F.Carrier))

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3800 in
/-- Evaluation of the Levi-stabilized swapped Jacquet integral on the seed.
The extra minus-identity scalar comes from the exchange of the pivot. -/
theorem adjacentSwappedJacquet_eq_gamma
    (ν : Measure Q₀) (κ : ℝ) (hn : AdjacentNormalization.{uF, uV} F m ψ μ ν κ)
    (hμ : IsRowSelfDual ψ μ r) (hβ : IsWhittakerPairingNormalized ψ m π₁ β ℓ₁ dn)
    (hπ₂ : IsSmooth π₂) (hcusp : IsSupercuspidal π₁) (hirr : π₁.IsIrreducible)
    (ω : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω)
    (Γ : RationalFunctions) (hΓ : HasAdjacentExchangeGamma F m π₁ π₂ ψ μ ℓ₁ ℓ₂ β hπ₁ hc Γ)
    (v : V₁) (v₂ : V₂) (hv : ℓ₁.val v ≠ 0)
    (hW : HasWhittakerCompactScalarCover F (1 + m) (fun g => ℓ₂.val (π₂ g v₂)))
    (s : ℂ) (hs : Γ.denom.eval (spectralPoint qF (1 - s)) ≠ 0)
    (f : (T).ShahidiSourceSpace hr hb s π₁ π₂) (φ : SchwartzBruhat IMat)
    (hf : IsRectangularExchangeSeed F m 0 π₁ π₂ s v v₂ f φ)
    (A : Gsum → V) (hA : HasIntertwiningIntegral r b ρ μI
      ((T).shahidiSourceEval hr hb s π₁ π₂ f) A)
    (y : ℂ) (hy : HasLeviSwappedJacquetIntegral m (1 + m) ψ (pairFunctional ℓ₁.val ℓ₂.val) μJ A y) :
    y = (ω (-1) : ℂ) ^ (r + 1) * Γ.eval (RingHom.id ℂ) (spectralPoint qF (1 - s)) *
      (κ : ℂ) * (ℓ₁.val v * ℓ₂.val v₂) * ∫ Z, rectangularExchangePhasedCutoff F m 0 ψ φ Z ∂μI := by
  have hℓ₁ : ℓ₁.val ≠ 0 := fun h => hv (by rw [h]; rfl)
  let : ν.IsOpenPosMeasure := hn.1
  let : IsFiniteMeasureOnCompacts ν := hn.2.1
  have hkir := hn.2.2.1 V₁ π₁ β ℓ₁ hirr hcusp hℓ₁ hβ
  obtain ⟨l₀, hl₀⟩ := adjacentExchangeColumnIntegral_eq_gamma F m π₁ π₂ ψ μ ℓ₁ ℓ₂ β hπ₁ hc
    ν κ hn hμ hβ hπ₂ hcusp hirr ω hω Γ hΓ v v₂ hv hW
  obtain ⟨l₁, _, hl₁⟩ := exists_adjacentExchangeColumnIntegral F m π₁ π₂ s ψ μ ℓ₁ ℓ₂ ν
    hπ₁.1 hπ₂ hcusp hirr hℓ₁ β hkir v v₂ hW f φ hf ω hω A hA y hy
  obtain ⟨t, ht, htr⟩ := hl₁ (max l₀ l₁) (le_max_right _ _)
  obtain ⟨S, hS, he⟩ := hl₀ _ (le_max_left _ _) t ht
  obtain ⟨P, hP, hSP, hval⟩ := htr S hS
  rw [hval, he P hP hSP s hs, pow_succ]
  ring

end Langlands.Shahidi
