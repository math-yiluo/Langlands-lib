import Langlands.Representation.Shahidi.EqualRankSupercuspidalUniform

/-! # First-block unramified twists of the stabilized comparison -/
noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d

variable {m n : ℕ}
  {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "a" => m + 1
local notation "b" => n + 1
local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "D" => twoBlocks a b ha hb
local notation "χ[" k "," t "]" => PadicField.TopologicalData.determinantComplexPower T k t
local notation "ρ" => pairRepresentation ha hb π₁ π₂
local notation "q" => PadicField.TopologicalData.residueCardinality T

/-- The inducing Levi character contributed by the first determinant twist. -/
def firstBlockPower (u : ℂ) : (D).Levi F.Carrier →* ℂˣ :=
  (χ[a, u]).comp (Pi.evalMonoidHom _ 0)

private theorem firstTwistedPair_eq (u s : ℂ) :
    (fun i : Fin 2 => twist (χ[![a, b] i, u / 2]) ((T).shahidiTwistedPair (s + u) π₁ π₂ i)) =
      (T).shahidiTwistedPair s (twist (χ[a, u]) π₁) π₂ := by
  funext i
  fin_cases i
  · change twist (χ[a, u / 2]) (twist (χ[a, (s + u) / 2]) π₁) =
      twist (χ[a, s / 2]) (twist (χ[a, u]) π₁)
    rw [twist_twist, twist_twist, ← PadicField.TopologicalData.determinantComplexPower_add,
      ← PadicField.TopologicalData.determinantComplexPower_add,
      show u / 2 + (s + u) / 2 = s / 2 + u by ring]
  · change twist (χ[b, u / 2]) (twist (χ[b, -((s + u) / 2)]) π₂) =
      twist (χ[b, -(s / 2)]) π₂
    rw [twist_twist, ← PadicField.TopologicalData.determinantComplexPower_add,
      show u / 2 + -((s + u) / 2) = -(s / 2) by ring]

set_option maxHeartbeats 3700000 in
/-- The actual twisted source functions at `s` are the original source
functions at `s+u` multiplied by the ambient determinant power `u/2`. -/
theorem shahidiSourceFunctions_twistFirst (u s : ℂ) :
    (T).shahidiSourceFunctions (twist (χ[a, u]) π₁) π₂ s =
      sectionTimesCharacter (χ[a + b, u / 2]) '' (T).shahidiSourceFunctions π₁ π₂ (s + u) := by
  let H := (D).parabolic F.Carrier
  let σ := (T).shahidiTwistedPair (s + u) π₁ π₂
  let σ' := (T).shahidiTwistedPair s (twist (χ[a, u]) π₁) π₂
  let η := determinantSpectralSmoothCharacter F (u / 2)
  let ρind (τ : ∀ i : Fin 2, Representation ℂ (GeneralLinear (![a, b] i) F.Carrier)
      (pairCarrier V₁ V₂ i)) :=
    twist ((T).parabolicHalfModulus D) (((D).blockTensor τ).comp ((D).leviProjection F.Carrier))
  let e := (T).normalizedProductDeterminantTwistEquiv D η σ
  have hσ : (fun i : Fin 2 => twist (η.toMonoidHom.comp determinant) (σ i)) = σ' :=
    firstTwistedPair_eq F π₁ π₂ u s
  let E := Induction.smoothInducedEquiv H (equivOfRepresentationEq (congrArg ρind hσ))
  let e' := e.toLinearEquiv.trans E.toLinearEquiv
  have hev (f : (T).ShahidiSourceSpace ha hb (s + u) π₁ π₂) :
      (T).shahidiSourceEval ha hb s (twist (χ[a, u]) π₁) π₂ (e' f) =
        sectionTimesCharacter (χ[a + b, u / 2]) ((T).shahidiSourceEval ha hb (s + u) π₁ π₂ f) := by
    funext g
    exact (T).normalizedProductDeterminantTwistEquiv_eval D η σ f g
  apply Set.ext
  intro f
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨e'.symm g, rfl⟩, (hev (e'.symm g)).symm.trans
      (congrArg ((T).shahidiSourceEval ha hb s (twist (χ[a, u]) π₁) π₂) (e'.apply_symm_apply g))⟩
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨e' f, hev f⟩

private theorem pairRepresentation_twistFirst (u : ℂ) :
    pairRepresentation ha hb (twist (χ[a, u]) π₁) π₂ =
      twist (firstBlockPower F (m := m) (n := n) u) ρ := by
  ext1 g
  change pairRepresentation ha hb (twist (χ[a, u]) π₁) π₂ g =
    (χ[a, u] (g 0) : ℂ) • ρ g
  have h := blockTensor_pairFamily_twist ha hb (χ[a, u])
    (1 : GeneralLinear b F.Carrier →* ℂˣ) π₁ π₂ g
  have h₁ : (((1 : GeneralLinear b F.Carrier →* ℂˣ) (g 1)) : ℂ) = 1 := rfl
  rwa [twist_one, h₁, mul_one] at h

private theorem exchangeCharacter_trivial (u : ℂ)
    (X : Matrix (Fin b) (Fin a) F.Carrier) :
    χ[a + b, u] (intertwiningUnipotent a b F.Carrier X) = 1 :=
  determinantComplexPower_upperUnipotent F (a + b) u
    ⟨_, swapRank_mem_upperUnipotent a b F.Carrier (upper_mem_upperUnipotent b a F.Carrier X)⟩

private theorem upperCharacter_trivial (u : ℂ)
    (X : Matrix (Fin a) (Fin b) F.Carrier) :
    χ[a + b, u] (upper a b F.Carrier X) = 1 :=
  determinantComplexPower_upperUnipotent F (a + b) u
    ⟨_, upper_mem_upperUnipotent a b F.Carrier X⟩

private theorem weylCharacter_trivial (u : ℂ) :
    χ[a + b, u] (blockWeyl a b F.Carrier) = 1 := by
  have hw := NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup
    (blockWeyl a b F.Carrier)
    ((GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
      ((Conductor.mem_integralSubgroup _ _ _).mp (OpenCell.blockWeyl_mem_integralSubgroup F m n)))
  apply Units.ext
  rw [PadicField.TopologicalData.determinantComplexPower_apply, hw]
  simp

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3500 in
/-- A twist on the first inducing representation translates the spectral
parameter by the exponent with all three measures unchanged. -/
theorem leviShahidiLocalCoefficient_twistFirst
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ μJ : Measure (Matrix (Fin b) (Fin a) F.Carrier))
    (μJ' : Measure (Matrix (Fin a) (Fin b) F.Carrier))
    (u : ℂ) (C : RatFunc ℂ)
    (hC : (T).IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C) :
    (T).IsLeviShahidiLocalCoefficient (twist (χ[a, u]) π₁) π₂ ψ μ μJ μJ'
      (rationalRescale (spectralShiftUnit q (T).residueCardinality_gt_one u) C) := by
  let χ₁ := χ[a, u]
  let χ₀ := firstBlockPower F (m := m) (n := n) u
  let η := χ[a + b, u / 2]
  let L : glFunctionals ψ m π₁ ≃ₗ[ℂ] glFunctionals ψ m (twist χ₁ π₁) :=
    twistFunctionalEquiv _ _ _ (determinantComplexPower_upperUnipotent F a u) π₁
  have hL (ℓ : glFunctionals ψ m π₁) : (L ℓ).val = ℓ.val := rfl
  have hχ₀ : IsOpen (χ₀.ker : Set ((D).Levi F.Carrier)) := by
    change IsOpen ((fun x : (D).Levi F.Carrier => (show GeneralLinear a F.Carrier from x 0)) ⁻¹'
      (χ₁.ker : Set (GeneralLinear a F.Carrier)))
    exact ((T).isOpen_ker_determinantComplexPower a u).preimage
      (continuous_apply (A := fun i : Fin (D).length => GeneralLinear ((D).size i) F.Carrier) 0)
  have hηw : η (blockWeyl a b F.Carrier) = 1 := weylCharacter_trivial F (m := m) (n := n) (u / 2)
  refine ⟨?_, ?_⟩
  · obtain ⟨ℓ₁, h₁, ℓ₂, h₂, h₁₀, h₂₀⟩ := hC.1
    exact ⟨(L ⟨ℓ₁, h₁⟩).val, (L ⟨ℓ₁, h₁⟩).property, ℓ₂, h₂, by rwa [hL], h₂₀⟩
  · intro ℓ₁ h₁ ℓ₂ h₂ h₁₀ h₂₀
    let L₁ := L.symm ⟨ℓ₁, h₁⟩
    have h := hC.2 L₁.val L₁.property ℓ₂ h₂ (by change ℓ₁ ≠ 0; exact h₁₀) h₂₀
    have h' := IsLeviLocalCoefficient.multiplySectionByCharacter η
      (exchangeCharacter_trivial F (m := m) (n := n) (u / 2))
      (upperCharacter_trivial F (m := m) (n := n) (u / 2)) h
    rw [hηw, Units.val_one, one_smul] at h'
    obtain ⟨A, hA⟩ := h'
    let c := spectralShiftUnit q (T).residueCardinality_gt_one u
    refine ⟨A - u.re, fun s hs => ?_⟩
    have hs' : A < (s + u).re := by rw [Complex.add_re]; linarith
    obtain ⟨hCreg, hex, hEq⟩ := hA (s + u) hs'
    have hpt : (c : ℂ) * spectralPoint q s = spectralPoint q (s + u) :=
      (spectralPoint_add (T).residueCardinality_gt_one s u).symm
    have hCreg' : RationalEvaluation.RegularAt C ((c : ℂ) * spectralPoint q s) := by rwa [hpt]
    have hval := rationalRescale_eval c C (spectralPoint q s) hCreg'
    rw [hpt] at hval
    have hS := shahidiSourceFunctions_twistFirst F π₁ π₂ u s
    refine ⟨rationalRescale_denom_ne_zero c C _ hCreg', ?_, ?_⟩
    · simp only [hS]
      exact hex
    · intro g hg
      simp only [hS] at hg
      obtain ⟨hval₀, A', z₁, z₂, hA', hJ, hJ', he⟩ := hEq g hg
      unfold SatisfiesLeviLocalCoefficientEquation
      rw [hval]
      refine ⟨hval₀, A', z₁, z₂, ?_, hJ, hJ', he⟩
      rw [pairRepresentation_twistFirst F π₁ π₂ u]
      intro g₀
      exact (SmoothWeakIntegral.hasIntegral_twist_iff ρ μ χ₀ hχ₀).mpr (hA' g₀)

set_option maxHeartbeats 2800000 in
/-- For the smaller first block, the same translation on the JPSS side
follows by placing that block in the test slot. -/
theorem leviLocalCoefficientGammaComparison_twistFirst (hmn : m < n)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (ω : F.Carrierˣ →* ℂˣ)
    (μ μJ : Measure (Matrix (Fin b) (Fin a) F.Carrier))
    (μJ' : Measure (Matrix (Fin a) (Fin b) F.Carrier)) (u : ℂ)
    (h : IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω μ μJ μJ') :
    IsLeviLocalCoefficientGammaComparison F ψ ν (twist (χ[a, u]) π₁) π₂ ω μ μJ μJ' := by
  obtain ⟨C, G, hC, hG, hCG⟩ := h
  let c := spectralShiftUnit q (T).residueCardinality_gt_one u
  have hC' := leviShahidiLocalCoefficient_twistFirst F π₁ π₂ ψ μ μJ μJ' u C hC
  have hg := (isPadicSymmetricGammaFactor_of_le hmn.le).mpr
    ((isPadicSymmetricGammaFactor_of_lt hmn).mp hG)
  have hG' := RankinSelberg.Padic.symmetricGammaFactor_determinantComplexPower_of_transport F
    unramifiedTwistGamma.{uF, uV, uV} ψ ν (smoothContragredient π₂) π₁ u G hg
  refine ⟨rationalRescale c C, rationalRescale c G, hC',
    (isPadicSymmetricGammaFactor_of_lt hmn).mpr ((isPadicSymmetricGammaFactor_of_le hmn.le).mp hG'), ?_⟩
  rw [hCG, RatFunc.smul_eq_C_mul, RatFunc.smul_eq_C_mul, map_mul, rationalRescale_C]

end Langlands.Shahidi
