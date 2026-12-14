import Langlands.Representation.Shahidi.IntertwiningReflection
import Langlands.Representation.RankinSelberg.UnequalRankBlockZeroCovariance
import Langlands.Representation.Whittaker.DualTransform
import Langlands.Representation.Conductor.OrderedUnramifiedTransport

/-! # Reversing the two inducing blocks in the Levi local coefficient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Whittaker

universe uF uV

section Parabolic

variable {K : Type uF} [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

local notation "D" => twoBlocks a b ha hb
local notation "E" => twoBlocks b a hb ha

private theorem reflect_first (i : Fin a) :
    (Fin.cast (Nat.add_comm a b) (i.castAdd b)).rev = i.rev.natAdd b := by
  ext
  simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  omega

private theorem reflect_second (i : Fin b) :
    (Fin.cast (Nat.add_comm a b) (i.natAdd a)).rev = i.rev.castAdd a := by
  ext
  simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- The reflected element of the reversed standard parabolic. -/
def reflectParabolic (g : (E).parabolic K) : (D).parabolic K :=
  ⟨blockReflection b a K g, by
    rw [twoBlocks_mem_parabolic_iff]
    intro i j
    rw [blockReflection_entry, reflect_first, reflect_second]
    exact (twoBlocks_mem_parabolic_iff hb ha K _).mp (g⁻¹).property j.rev i.rev⟩

theorem leviProjection_reflectParabolic (g : (E).parabolic K) :
    (D).leviProjection K (reflectParabolic ha hb g) = reflectedLevi ha hb K ((E).leviProjection K g) := by
  apply (twoBlockLeviEquiv ha hb K).injective
  apply Prod.ext
  · change (D).leviProjection K (reflectParabolic ha hb g) 0 = quotientReflection a K ((E).leviProjection K g 1)
    ext i j
    erw [twoBlocks_leviProjection_first, reflectParabolic, blockReflection_entry, reflect_first, reflect_first, quotientReflection_apply,
      weylLong_conjugate_entry, inverseTranspose_entry]
  · change (D).leviProjection K (reflectParabolic ha hb g) 1 = quotientReflection b K ((E).leviProjection K g 0)
    ext i j
    erw [twoBlocks_leviProjection_second, reflectParabolic, blockReflection_entry, reflect_second, reflect_second, quotientReflection_apply,
      weylLong_conjugate_entry, inverseTranspose_entry]
    have he := (twoBlocks_leviProjection_first hb ha K (g⁻¹) j.rev i.rev).symm
    rw [map_inv] at he
    exact he

private theorem weight_reflect (abv : AbsoluteValue K ℝ) (g : GeneralLinear a K) (z : ℂ) :
    determinantWeight abv (quotientReflection a K g) z = determinantWeight abv g (-z) := by
  rw [quotientReflection_apply, determinantWeight_mul, determinantWeight_mul,
    mul_comm (determinantWeight abv (weylLong a K) z), mul_assoc,
    ← determinantWeight_mul, weylLong_mul_self, determinantWeight_inverseTranspose]
  simp [determinantWeight]

theorem sourceScalar_reflectedLevi (abv : AbsoluteValue K ℝ) (s : ℂ) (l : (E).Levi K) :
    sourceScalar abv ha hb s (reflectedLevi ha hb K l) = sourceScalar abv hb ha s l := by
  change determinantWeight abv (quotientReflection a K (l 1)) ((s + b) / 2) *
    determinantWeight abv (quotientReflection b K (l 0)) (-((s + a) / 2)) = _
  erw [weight_reflect, weight_reflect, neg_neg, mul_comm]
  rfl

end Parabolic

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d

variable {m n : ℕ}
  {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "a" => (m + 1)
local notation "b" => (n + 1)
local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "D" => twoBlocks a b ha hb
local notation "E" => twoBlocks b a hb ha
local notation "R₁" => reflectedBlock π₁
local notation "R₂" => reflectedBlock π₂

set_option maxHeartbeats 1500000 in
theorem reflectPairFunction_mem_shahidiSourceFunctions (s : ℂ)
    {f : GeneralLinear (a + b) F.Carrier → PiTensorProduct ℂ (pairCarrier V₁ V₂)}
    (hf : f ∈ (T).shahidiSourceFunctions π₁ π₂ s) :
    reflectPairFunction a b f ∈ (T).shahidiSourceFunctions R₂ R₁ s := by
  obtain ⟨v, rfl⟩ := hf
  let f := (T).shahidiSourceEval ha hb s π₁ π₂ v
  let g := reflectPairFunction a b f
  let σ := (T).shahidiSourceInducing hb ha s R₂ R₁
  obtain ⟨K, hK⟩ := v.property
  let U := K.comap (blockReflection b a F.Carrier).toMonoidHom (continuous_blockReflection b a F.Carrier)
  refine ⟨Induction.smoothFunctionOf _ σ g ?_ U ?_, rfl⟩
  · intro l x
    let L := reflectParabolic ha hb l
    have hl : blockReflection b a F.Carrier l.val = L.val := rfl
    have hf : f (L.val * blockReflection b a F.Carrier x) =
        sourceScalar (T).shahidiAbsoluteValue ha hb s ((D).leviProjection F.Carrier L) •
          pairRepresentation ha hb π₁ π₂ ((D).leviProjection F.Carrier L) (f (blockReflection b a F.Carrier x)) :=
      (T).shahidiSource_covariant ha hb s π₁ π₂ v L _
    have hp := pairFlip_reflectedLevi ha hb π₁ π₂ ((E).leviProjection F.Carrier l)
      (pairFlip (f (blockReflection b a F.Carrier x)))
    rw [pairFlip_pairFlip] at hp
    unfold g reflectPairFunction
    rw [map_mul, hl, hf, map_smul, leviProjection_reflectParabolic, sourceScalar_reflectedLevi,
      ← hp, pairFlip_pairFlip, (T).isSourceCovariance_shahidiSource hb ha s R₂ R₁]
  · intro k x
    have h := congrArg (fun φ => φ.1 (blockReflection b a F.Carrier x))
      (hK ⟨blockReflection b a F.Carrier k, k.2⟩)
    unfold g reflectPairFunction
    rw [map_mul]
    exact congrArg pairFlip h

@[simp] theorem reflectedBlock_twice : reflectedBlock R₁ = π₁ := by
  ext g v
  change π₁ (quotientReflection a F.Carrier (quotientReflection a F.Carrier g)) v = π₁ g v
  rw [quotientReflection_involutive]

theorem shahidiSourceFunctions_reflection_iff (s : ℂ)
    (f : GeneralLinear (a + b) F.Carrier → PiTensorProduct ℂ (pairCarrier V₁ V₂)) :
    f ∈ (T).shahidiSourceFunctions π₁ π₂ s ↔
      reflectPairFunction a b f ∈ (T).shahidiSourceFunctions R₂ R₁ s := by
  refine ⟨reflectPairFunction_mem_shahidiSourceFunctions F π₁ π₂ s, fun h => ?_⟩
  have h' := reflectPairFunction_mem_shahidiSourceFunctions F R₂ R₁ s h
  rwa [reflectPairFunction_twice, reflectedBlock_twice F, reflectedBlock_twice F] at h'

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

theorem glFunctional_reflectedBlock {ℓ : V₁ →ₗ[ℂ] ℂ} (h : ℓ ∈ glFunctionals ψ m π₁) :
    ℓ ∈ glFunctionals (ψ.scale (-1)) m R₁ := by
  intro u v
  change ℓ (π₁ (quotientReflection a F.Carrier u.val) v) =
    (standardCharacter (ψ.scale (-1)) m u : ℂ) * ℓ v
  rw [quotientReflection_apply, Conductor.OrderedUnramifiedTransport.standardCharacter_scale_neg_one]
  have he := h (reflectedUnipotent u) v
  rw [standardCharacter_reflected] at he
  exact he

set_option maxHeartbeats 1500000 in
/-- The reflected coefficient, with the opposite character and reversed inducing blocks,
works for the original pair with the same two scalar measures. -/
theorem leviShahidiLocalCoefficient_of_reflection
    (μ ν : AdditiveHaarMeasure F.Carrier) (C : RatFunc ℂ)
    (h : (T).IsLeviShahidiLocalCoefficient R₂ R₁ (ψ.scale (-1))
      (rectangularMeasure μ a b) (rectangularMeasure ν a b) (rectangularMeasure ν b a) C) :
    (T).IsLeviShahidiLocalCoefficient π₁ π₂ ψ
      (rectangularMeasure μ b a) (rectangularMeasure ν b a) (rectangularMeasure ν a b) C := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ℓ₂, h₂, ℓ₁, h₁, hn₂, hn₁⟩ := h.1
    have h₁' := glFunctional_reflectedBlock F R₁ (ψ.scale (-1)) h₁
    have h₂' := glFunctional_reflectedBlock F R₂ (ψ.scale (-1)) h₂
    simp only [reflectedBlock_twice F, UnitaryAdditiveCharacter.scale_scale,
      neg_mul_neg, one_mul, UnitaryAdditiveCharacter.scale_one] at h₁' h₂'
    exact ⟨ℓ₁, h₁', ℓ₂, h₂', hn₁, hn₂⟩
  · intro ℓ₁ h₁ ℓ₂ h₂ hn₁ hn₂
    have h' := h.2 ℓ₂ (glFunctional_reflectedBlock F π₂ ψ h₂)
      ℓ₁ (glFunctional_reflectedBlock F π₁ ψ h₁) hn₂ hn₁
    exact isLeviLocalCoefficient_of_reflection μ π₁ π₂ ψ ℓ₁ ℓ₂ ν
      (shahidiSourceFunctions_reflection_iff F π₁ π₂) h'

end Langlands.Shahidi
