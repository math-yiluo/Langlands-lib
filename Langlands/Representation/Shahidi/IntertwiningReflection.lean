import Langlands.Representation.Shahidi.LeviJacquetReflection
import Langlands.Representation.Shahidi.TensorBridge
import Langlands.Representation.Shahidi.LeviLocalCoefficient
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentWeakIntegral
import Langlands.HarmonicAnalysis.SmoothWeakFubini

/-! # Reflection of the weak intertwining integral and the coefficient equation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {F : Type uF} [Field F] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
  {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear m F) V₁)
  (π₂ : Representation ℂ (GeneralLinear n F) V₂)

/-- Pullback by the unsigned long Weyl conjugate of inverse transpose. -/
abbrev reflectedBlock : Representation ℂ (GeneralLinear m F) V₁ :=
  π₁.comp (quotientReflection m F).toMonoidHom

/-- The reflected map from the reversed Levi to the original Levi. -/
def reflectedLevi (F : Type uF) [Field F] :
    (twoBlocks n m hn hm).Levi F ≃* (twoBlocks m n hm hn).Levi F :=
  ((twoBlockLeviSwap hm hn F).trans (twoBlockLeviEquiv hm hn F)).trans
    (((quotientReflection m F).prodCongr (quotientReflection n F)).trans
      (twoBlockLeviEquiv hm hn F).symm)

@[simp] theorem reflectedLevi_first (l : (twoBlocks n m hn hm).Levi F) :
    reflectedLevi hm hn F l 0 = quotientReflection m F (l 1) := rfl

@[simp] theorem reflectedLevi_second (l : (twoBlocks n m hn hm).Levi F) :
    reflectedLevi hm hn F l 1 = quotientReflection n F (l 0) := rfl

local notation "P" => PiTensorProduct ℂ (pairCarrier V₁ V₂)
local notation "Q" => PiTensorProduct ℂ (pairCarrier V₂ V₁)
local notation "ρ" => pairRepresentation hm hn π₁ π₂
local notation "σ" => pairRepresentation hn hm (reflectedBlock π₂) (reflectedBlock π₁)

theorem pairFlip_reflectedLevi (l : (twoBlocks n m hn hm).Levi F) (v : Q) :
    pairFlip (σ l v) = ρ (reflectedLevi hm hn F l) (pairFlip v) := by
  obtain ⟨y, rfl⟩ := (pairTensorEquiv V₂ V₁).symm.surjective v
  induction y using TensorProduct.inductionOn with
  | tmul v₂ v₁ =>
    rw [pairTensorEquiv_symm_tmul, blockTensor_pairTensor hn hm (reflectedBlock π₂) (reflectedBlock π₁),
      pairFlip_pairTensor, pairFlip_pairTensor, blockTensor_pairTensor hm hn π₁ π₂]
    rfl
  | add y z hy hz => simp only [map_add, hy, hz]

/-- Precompose with the ambient reflection and flip the values. -/
def reflectPairFunction (m n : ℕ) (f : GeneralLinear (m + n) F → P) : GeneralLinear (n + m) F → Q :=
  fun g => pairFlip (f (blockReflection n m F g))

@[simp] theorem reflectPairFunction_twice (f : GeneralLinear (m + n) F → P) :
    reflectPairFunction n m (reflectPairFunction m n f) = f := by
  funext g
  simp only [reflectPairFunction, blockReflection_involutive, pairFlip_pairFlip]

variable [TopologicalSpace F] [IsTopologicalRing F]

theorem continuous_reflectedLevi : Continuous (reflectedLevi hm hn F) := by
  let e := twoBlockLeviContinuousEquiv hn hm F
  exact (twoBlockLeviContinuousEquiv hm hn F).symm.continuous.comp
    ((((quotientReflectionContinuous m F).continuous).comp e.continuous.snd).prodMk
      (((quotientReflectionContinuous n F).continuous).comp e.continuous.fst))

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [T2Space F]
  [LocallyCompactSpace F] [∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F)]
  (μ : AdditiveHaarMeasure F)

theorem hasIntertwiningIntegral_of_reflection {f : GeneralLinear (m + n) F → P}
    {B : GeneralLinear (n + m) F → Q}
    (h : HasIntertwiningIntegral n m σ (rectangularMeasure μ m n) (reflectPairFunction m n f) B) :
    HasIntertwiningIntegral m n ρ (rectangularMeasure μ n m) f (reflectPairFunction n m B) := by
  let A : (σ).IntertwiningMap ((ρ).comp (reflectedLevi hm hn F).toMonoidHom) :=
    { toLinearMap := pairFlip.toLinearMap
      isIntertwining' := fun l => LinearMap.ext (pairFlip_reflectedLevi hm hn π₁ π₂ l) }
  intro g
  have ha := (h (blockReflection m n F g)).map_of_comp (reflectedLevi hm hn F).toMonoidHom
    (continuous_reflectedLevi hm hn) A
  have hb := (SmoothWeakIntegral.hasIntegral_measurePreserving_equiv_iff
    (radicalReflectionMeasurable (F := F) n m) (measurePreserving_radicalReflection μ n m) _ _).mp ha
  have he (X : Matrix (Fin n) (Fin m) F) :
      A (intertwiningIntegrand n m (blockReflection m n F g) (reflectPairFunction m n f)
        (radicalReflectionMeasurable n m X)) = intertwiningIntegrand m n g f X := by
    change pairFlip (intertwiningIntegrand n m _ (reflectPairFunction m n f) (radicalReflection n m F X)) = _
    rw [intertwiningIntegrand_apply, intertwiningIntegrand_apply, ← blockReflection_blockWeyl m n,
      ← blockReflection_intertwiningUnipotent, ← map_mul, ← map_mul]
    simp only [reflectPairFunction, blockReflection_involutive, pairFlip_pairFlip]
  simp only [he] at hb
  exact hb

section Coefficient

variable {a b : ℕ} (π : Representation ℂ (GeneralLinear (a + 1) F) V₁)
  (τ : Representation ℂ (GeneralLinear (b + 1) F) V₂)
  (ψ : UnitaryAdditiveCharacter F) (ℓ : V₁ →ₗ[ℂ] ℂ) (L : V₂ →ₗ[ℂ] ℂ)
  (ν : AdditiveHaarMeasure F)

local notation "r" => (a + 1)
local notation "t" => (b + 1)
local notation "ρ₀" => pairRepresentation (Nat.succ_pos a) (Nat.succ_pos b) π τ
local notation "σ₀" => pairRepresentation (Nat.succ_pos b) (Nat.succ_pos a)
  (reflectedBlock τ) (reflectedBlock π)

/-- Pull back a rational coefficient equation for a family of reflected sections. -/
theorem isLeviLocalCoefficient_of_reflection
    {q : ℕ} {C : RatFunc ℂ}
    {S : ℂ → Set (GeneralLinear (r + t) F → P)} {U : ℂ → Set (GeneralLinear (t + r) F → Q)}
    (hS : ∀ s f, f ∈ S s ↔ reflectPairFunction r t f ∈ U s)
    (h : IsLeviLocalCoefficient b a (ψ.scale (-1)) σ₀ (pairFunctional L ℓ) (pairFunctional L ℓ)
      (rectangularMeasure μ r t) (rectangularMeasure ν r t) (rectangularMeasure ν t r) q U C) :
    IsLeviLocalCoefficient a b ψ ρ₀ (pairFunctional ℓ L) (pairFunctional ℓ L)
      (rectangularMeasure μ t r) (rectangularMeasure ν t r) (rectangularMeasure ν r t) q S C := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun s hs => ?_⟩
  obtain ⟨hreg, ⟨g, hg, z, hJ, hz⟩, hEq⟩ := hA s hs
  refine ⟨hreg, ⟨reflectPairFunction t r g, (hS _ _).mpr ?_, z, ?_, hz⟩, ?_⟩
  · rwa [reflectPairFunction_twice]
  · refine hasLeviJacquetIntegral_of_reflection ν a b ψ (fun x => ?_) hJ
    rw [reflectPairFunction, pairFunctional_pairFlip]
  · intro f hf
    obtain ⟨hc, B, y, w, hB, h₁, h₂, he⟩ := hEq _ ((hS _ f).mp hf)
    refine ⟨hc, reflectPairFunction t r B, y, w,
      hasIntertwiningIntegral_of_reflection (Nat.succ_pos a) (Nat.succ_pos b) π τ μ hB,
      hasLeviJacquetIntegral_of_reflection ν a b ψ (fun x => ?_) h₁,
      hasLeviSwappedJacquetIntegral_of_reflection ν a b ψ (fun x => ?_) h₂, he⟩
    · rw [reflectPairFunction, blockReflection_involutive, pairFunctional_pairFlip]
    · rw [reflectPairFunction, pairFunctional_pairFlip]

end Coefficient

end Langlands.Shahidi
