import Langlands.Representation.Shahidi.LeviLocalCoefficient
import Langlands.Representation.RankinSelberg.RationalEvaluation

/-!
# Character transport of the Levi local-coefficient equation

Multiplying a section by a character of the ambient group that is trivial
on the two radicals gives a scalar at each Weyl representative. The
source Jacquet integral acquires the Weyl scalar. The intertwining integral
and swapped Jacquet integral together have canceling Weyl scalars.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory SmoothWeakIntegral RankinSelberg RationalEvaluation

universe uF uG uV

variable {F : Type uF} [Field F] [TopologicalSpace F] [MeasurableSpace F]
  {H : Type uG} [Group H] [TopologicalSpace H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ H V}
  {m n : ℕ} {ψ : UnitaryAdditiveCharacter F} {ℓ ℓ' : V →ₗ[ℂ] ℂ}
  {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F)}
  {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F)}

local notation "G" => GeneralLinear (m + 1 + (n + 1)) F
local notation "w" => blockWeyl (m + 1) (n + 1) F

/-- Multiply a section pointwise by an ambient group character. -/
def sectionTimesCharacter {J : Type*} [Monoid J]
    (χ : J →* ℂˣ) (f : J → V) : J → V :=
  fun g => (χ g : ℂ) • f g

omit [TopologicalSpace F] in
/-- The weak intertwining integral gains the character at the Weyl
representative and at the argument of the resulting function. -/
theorem HasIntertwiningIntegral.multiplySectionByCharacter
    (χ : G →* ℂˣ)
    (hExchange : ∀ X, χ (intertwiningUnipotent (m + 1) (n + 1) F X) = 1)
    {f A : G → V} (h : HasIntertwiningIntegral (m + 1) (n + 1) ρ μ f A) :
    HasIntertwiningIntegral (m + 1) (n + 1) ρ μ (sectionTimesCharacter χ f)
      ((χ w : ℂ) • sectionTimesCharacter χ A) := by
  intro g
  have he : intertwiningIntegrand (m + 1) (n + 1) g (sectionTimesCharacter χ f) =
      ((χ w : ℂ) * (χ g : ℂ)) • intertwiningIntegrand (m + 1) (n + 1) g f := by
    funext X
    simp only [intertwiningIntegrand_apply, sectionTimesCharacter, Pi.smul_apply,
      map_mul, hExchange, mul_one, Units.val_mul]
  rw [he]
  simpa only [sectionTimesCharacter, Pi.smul_apply, mul_smul] using
    HasIntegral.smul ((χ w : ℂ) * (χ g : ℂ)) (h g)

/-- The stable source integral gains the character at the block Weyl
representative. -/
theorem HasLeviJacquetIntegral.multiplySectionByCharacter
    (χ : G →* ℂˣ)
    (hExchange : ∀ X, χ (intertwiningUnipotent (m + 1) (n + 1) F X) = 1)
    {f : G → V} {z : ℂ} (h : HasLeviJacquetIntegral m n ψ ℓ μJ f z) :
    HasLeviJacquetIntegral m n ψ ℓ μJ (sectionTimesCharacter χ f) ((χ w : ℂ) * z) := by
  apply HasActionStableIntegral.congr (HasActionStableIntegral.smul h (χ w : ℂ))
  intro X
  simp only [Pi.smul_apply, jacquetIntegrand_apply, sectionTimesCharacter,
    map_mul, hExchange, mul_one, map_smul, smul_eq_mul]
  exact mul_left_comm _ _ _

/-- The character at the inverse Weyl representative cancels the scalar
already acquired by the intertwining integral. -/
theorem HasLeviSwappedJacquetIntegral.multiplyIntertwiningByCharacter
    (χ : G →* ℂˣ)
    (hUpper : ∀ X, χ (upper (m + 1) (n + 1) F X) = 1)
    {A : G → V} {z : ℂ} (h : HasLeviSwappedJacquetIntegral m n ψ ℓ' μJ' A z) :
    HasLeviSwappedJacquetIntegral m n ψ ℓ' μJ'
      ((χ w : ℂ) • sectionTimesCharacter χ A) z := by
  apply HasActionStableIntegral.congr h
  intro X
  simp only [swappedJacquetIntegrand_apply, Pi.smul_apply, sectionTimesCharacter,
    map_mul, hUpper, mul_one, map_inv, ← mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- Character transport multiplies the coefficient of a section by the
character at the Weyl representative. -/
theorem SatisfiesLeviLocalCoefficientEquation.multiplySectionByCharacter
    (χ : G →* ℂˣ)
    (hExchange : ∀ X, χ (intertwiningUnipotent (m + 1) (n + 1) F X) = 1)
    (hUpper : ∀ X, χ (upper (m + 1) (n + 1) F X) = 1)
    {f : G → V} {d : ℂ}
    (h : SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ' f d) :
    SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ'
      (sectionTimesCharacter χ f) ((χ w : ℂ) * d) := by
  obtain ⟨hd, A, z, z', hA, hz, hz', hEq⟩ := h
  have hw := Units.ne_zero (χ w)
  refine ⟨mul_ne_zero hw hd, (χ w : ℂ) • sectionTimesCharacter χ A,
    (χ w : ℂ) * z, z', hA.multiplySectionByCharacter χ hExchange,
    hz.multiplySectionByCharacter χ hExchange, hz'.multiplyIntertwiningByCharacter χ hUpper, ?_⟩
  rw [hEq]
  field_simp

/-- Transport a rational coefficient to the character-translated family
with its Weyl scalar. -/
theorem IsLeviLocalCoefficient.multiplySectionByCharacter
    (χ : G →* ℂˣ)
    (hExchange : ∀ X, χ (intertwiningUnipotent (m + 1) (n + 1) F X) = 1)
    (hUpper : ∀ X, χ (upper (m + 1) (n + 1) F X) = 1)
    {q : ℕ} {S : ℂ → Set (G → V)} {C : RatFunc ℂ}
    (h : IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' μ μJ μJ' q S C) :
    IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' μ μJ μJ' q
      (fun s => sectionTimesCharacter χ '' S s) ((χ w : ℂ) • C) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun s hs => ?_⟩
  obtain ⟨hC, ⟨f, hf, z, hz, hz₀⟩, hEq⟩ := hb s hs
  let t := spectralPoint q s
  have hw : RegularAt (RatFunc.C (χ w : ℂ)) t := by simp [RegularAt]
  change RegularAt C t at hC
  refine ⟨?_, ⟨sectionTimesCharacter χ f, ⟨f, hf, rfl⟩, (χ w : ℂ) * z,
    hz.multiplySectionByCharacter χ hExchange, mul_ne_zero (Units.ne_zero _) hz₀⟩, ?_⟩
  · change RegularAt ((χ w : ℂ) • C) t
    rw [RatFunc.smul_eq_C_mul]
    exact hw.mul hC
  · rintro _ ⟨g, hg, rfl⟩
    change SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ'
      (sectionTimesCharacter χ g) (RatFunc.eval (RingHom.id ℂ) t ((χ w : ℂ) • C))
    rw [RatFunc.smul_eq_C_mul, eval_mul hw hC, RatFunc.eval_C, RingHom.id_apply]
    exact (hEq g hg).multiplySectionByCharacter χ hExchange hUpper

end Langlands.Shahidi
