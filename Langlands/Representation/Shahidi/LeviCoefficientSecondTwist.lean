import Langlands.Representation.Shahidi.LeviCoefficientAmbientCharacter
import Langlands.Representation.Shahidi.OpenCellValue
import Langlands.Representation.Induction.NormalizedProductCharacterTwist
import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.Plancherel.StandardIntertwiningAmbientTwist
import Langlands.Representation.RankinSelberg.TwoBlockJacquetConvergenceStatement
import Langlands.Representation.RankinSelberg.SpectralRescaling

/-! # The unramified second-block twist of the local coefficient -/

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

/-- The smooth scalar character with unramified exponent `u`. -/
def determinantSpectralSmoothCharacter (u : ℂ) : Induction.SmoothCharacter ℂ F.Carrierˣ :=
  let z := LocalFactor.spectralParameter (T).residueCardinality (T).residueCardinality_real_pos u
  ⟨(T).unramifiedCharacter z, (T).isOpen_ker_unramifiedCharacter z⟩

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

private theorem secondTwistedPair_eq (u s : ℂ) :
    (fun i : Fin 2 => twist (χ[![a, b] i, u / 2]) ((T).shahidiTwistedPair (s - u) π₁ π₂ i)) =
      (T).shahidiTwistedPair s π₁ (twist (χ[b, u]) π₂) := by
  funext i
  fin_cases i
  · change twist (χ[a, u / 2]) (twist (χ[a, (s - u) / 2]) π₁) =
      twist (χ[a, s / 2]) π₁
    rw [twist_twist, ← PadicField.TopologicalData.determinantComplexPower_add]
    rw [show u / 2 + (s - u) / 2 = s / 2 by ring]
  · change twist (χ[b, u / 2]) (twist (χ[b, -((s - u) / 2)]) π₂) =
      twist (χ[b, -(s / 2)]) (twist (χ[b, u]) π₂)
    rw [twist_twist, twist_twist, ← PadicField.TopologicalData.determinantComplexPower_add,
      ← PadicField.TopologicalData.determinantComplexPower_add]
    rw [show u / 2 + -((s - u) / 2) = -(s / 2) + u by ring]

set_option maxHeartbeats 3700000 in
/-- The actual twisted source functions at `s` are the original source
functions at `s-u` multiplied by the ambient determinant power `u/2`. -/
theorem shahidiSourceFunctions_twistSecond (u s : ℂ) :
    (T).shahidiSourceFunctions π₁ (twist (χ[b, u]) π₂) s =
      sectionTimesCharacter (χ[a + b, u / 2]) '' (T).shahidiSourceFunctions π₁ π₂ (s - u) := by
  let H := (D).parabolic F.Carrier
  let σ := (T).shahidiTwistedPair (s - u) π₁ π₂
  let σ' := (T).shahidiTwistedPair s π₁ (twist (χ[b, u]) π₂)
  let η := determinantSpectralSmoothCharacter F (u / 2)
  let ρind (τ : ∀ i : Fin 2, Representation ℂ (GeneralLinear (![a, b] i) F.Carrier)
      (pairCarrier V₁ V₂ i)) :=
    twist ((T).parabolicHalfModulus D) (((D).blockTensor τ).comp ((D).leviProjection F.Carrier))
  let e := (T).normalizedProductDeterminantTwistEquiv D η σ
  have hσ : (fun i : Fin 2 => twist (η.toMonoidHom.comp determinant) (σ i)) = σ' :=
    secondTwistedPair_eq F π₁ π₂ u s
  let E := Induction.smoothInducedEquiv H (equivOfRepresentationEq (congrArg ρind hσ))
  let e' := e.toLinearEquiv.trans E.toLinearEquiv
  have hev (f : (T).ShahidiSourceSpace ha hb (s - u) π₁ π₂) :
      (T).shahidiSourceEval ha hb s π₁ (twist (χ[b, u]) π₂) (e' f) =
        sectionTimesCharacter (χ[a + b, u / 2]) ((T).shahidiSourceEval ha hb (s - u) π₁ π₂ f) := by
    funext g
    exact (T).normalizedProductDeterminantTwistEquiv_eval D η σ f g
  apply Set.ext
  intro f
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨e'.symm g, rfl⟩, (hev (e'.symm g)).symm.trans
      (congrArg ((T).shahidiSourceEval ha hb s π₁ (twist (χ[b, u]) π₂)) (e'.apply_symm_apply g))⟩
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨e' f, hev f⟩

private theorem pairRepresentation_twistSecond (u : ℂ) :
    pairRepresentation ha hb π₁ (twist (χ[b, u]) π₂) =
      twist ((χ[b, u]).comp (Pi.evalMonoidHom _ 1)) ρ := by
  ext1 g
  change pairRepresentation ha hb π₁ (twist (χ[b, u]) π₂) g =
    (χ[b, u] (g 1) : ℂ) • ρ g
  have h := blockTensor_pairFamily_twist ha hb (1 : GeneralLinear a F.Carrier →* ℂˣ)
    (χ[b, u]) π₁ π₂ g
  have h₁ : (((1 : GeneralLinear a F.Carrier →* ℂˣ) (g 0)) : ℂ) = 1 := rfl
  rwa [twist_one, h₁, one_mul] at h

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

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3400 in
/-- The local coefficient for the second determinant twist is the original
coefficient with its spectral parameter shifted by `-u`. -/
theorem leviShahidiLocalCoefficient_twistSecond
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ μJ : Measure (Matrix (Fin b) (Fin a) F.Carrier))
    (μJ' : Measure (Matrix (Fin a) (Fin b) F.Carrier))
    (u : ℂ) (C : RatFunc ℂ)
    (hC : (T).IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C) :
    (T).IsLeviShahidiLocalCoefficient π₁ (twist (χ[b, u]) π₂) ψ μ μJ μJ'
      (rationalRescale (spectralShiftUnit q (T).residueCardinality_gt_one (-u)) C) := by
  let χ₂ := χ[b, u]
  let χ₀ : (D).Levi F.Carrier →* ℂˣ := χ₂.comp (Pi.evalMonoidHom _ 1)
  let η := χ[a + b, u / 2]
  let L : glFunctionals ψ n π₂ ≃ₗ[ℂ] glFunctionals ψ n (twist χ₂ π₂) :=
    twistFunctionalEquiv _ _ _ (determinantComplexPower_upperUnipotent F b u) π₂
  have hL (ℓ : glFunctionals ψ n π₂) : (L ℓ).val = ℓ.val := rfl
  have hχ₀ : IsOpen (χ₀.ker : Set ((D).Levi F.Carrier)) := by
    change IsOpen ((fun x : (D).Levi F.Carrier => (show GeneralLinear b F.Carrier from x 1)) ⁻¹'
      (χ₂.ker : Set (GeneralLinear b F.Carrier)))
    exact ((T).isOpen_ker_determinantComplexPower b u).preimage
      (continuous_apply (A := fun i : Fin (D).length => GeneralLinear ((D).size i) F.Carrier) 1)
  have hηw : η (blockWeyl a b F.Carrier) = 1 := weylCharacter_trivial F (m := m) (n := n) (u / 2)
  refine ⟨?_, ?_⟩
  · obtain ⟨ℓ₁, h₁, ℓ₂, h₂, h₁₀, h₂₀⟩ := hC.1
    exact ⟨ℓ₁, h₁, (L ⟨ℓ₂, h₂⟩).val, (L ⟨ℓ₂, h₂⟩).property, h₁₀,
      by rwa [hL]⟩
  · intro ℓ₁ h₁ ℓ₂ h₂ h₁₀ h₂₀
    let L₂ := L.symm ⟨ℓ₂, h₂⟩
    obtain ⟨A, hA⟩ := hC.2 ℓ₁ h₁ L₂.val L₂.property h₁₀ (by change ℓ₂ ≠ 0; exact h₂₀)
    let c := spectralShiftUnit q (T).residueCardinality_gt_one (-u)
    refine ⟨A + u.re, fun s hs => ?_⟩
    have hs' : A < (s - u).re := by
      rw [Complex.sub_re]
      linarith
    obtain ⟨hCreg, ⟨f, hf, x, hx, hx₀⟩, hEq⟩ := hA (s - u) hs'
    have hpt : (c : ℂ) * spectralPoint q s = spectralPoint q (s - u) := by
      change spectralPoint q (-u) * spectralPoint q s = _
      rw [← spectralPoint_add (T).residueCardinality_gt_one, sub_eq_add_neg]
    have hCreg' : RationalEvaluation.RegularAt C ((c : ℂ) * spectralPoint q s) := by
      rwa [hpt]
    have hval := rationalRescale_eval c C (spectralPoint q s) hCreg'
    rw [hpt] at hval
    have hS := shahidiSourceFunctions_twistSecond F π₁ π₂ u s
    have hx' := hx.multiplySectionByCharacter η (exchangeCharacter_trivial F (u / 2))
    change HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁ ℓ₂) μJ
      (sectionTimesCharacter η f) ((η (blockWeyl a b F.Carrier) : ℂ) * x) at hx'
    rw [hηw, Units.val_one, one_mul] at hx'
    have hf' : sectionTimesCharacter η f ∈ (T).shahidiSourceFunctions π₁ (twist χ₂ π₂) s := by
      rw [hS]
      exact ⟨f, hf, rfl⟩
    refine ⟨rationalRescale_denom_ne_zero c C _ hCreg',
      ⟨sectionTimesCharacter η f, hf', x, hx', hx₀⟩, ?_⟩
    intro g hg
    change g ∈ (T).shahidiSourceFunctions π₁ (twist χ₂ π₂) s at hg
    rw [hS] at hg
    obtain ⟨f', hF, rfl⟩ := hg
    have h := (hEq f' hF).multiplySectionByCharacter η
      (exchangeCharacter_trivial F (u / 2)) (upperCharacter_trivial F (u / 2))
    rw [hηw, Units.val_one, one_mul] at h
    obtain ⟨hval₀, A', z₁, z₂, hA', hJ, hJ', he⟩ := h
    unfold SatisfiesLeviLocalCoefficientEquation
    rw [hval]
    refine ⟨hval₀, A', z₁, z₂, ?_, hJ, hJ', he⟩
    rw [pairRepresentation_twistSecond F π₁ π₂ u]
    intro g₀
    exact (SmoothWeakIntegral.hasIntegral_twist_iff ρ μ χ₀ hχ₀).mpr (hA' g₀)

end Langlands.Shahidi
