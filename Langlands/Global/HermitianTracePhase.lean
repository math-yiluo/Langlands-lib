import Langlands.Shimura.Unitary.RationalTrace

/-! # Trace polarizations and inversion of symmetric frequencies -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.Algebra

namespace Langlands.Global.WeilSiegel

variable {R D : Type*} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D)
    (a : D)

local notation "V" => (D × D × D)

/-- The diagonal line and the hyperbolic plane, paired in the right module convention. -/
def framePair (x y : V) : D :=
  σ x.1 * a * y.1 + (σ x.2.1 * y.2.2 + σ x.2.2 * y.2.1)

/-- Right multiplication on the three coordinates. -/
def frameRight (t : D) (x : V) : V := (x.1 * t, x.2.1 * t, x.2.2 * t)

omit [Algebra R D] in
theorem frameRight_add (t : D) (x y : V) :
    frameRight t (x + y) = frameRight t x + frameRight t y := by
  simp [frameRight, add_mul]

omit [Algebra R D] in
theorem frameRight_mul (t u : D) (x : V) : frameRight (t * u) x = frameRight u (frameRight t x) := by
  simp [frameRight, mul_assoc]

omit [Algebra R D] in
/-- An invertible frequency acts by an additive automorphism. -/
def frameRightEquiv (t : Dˣ) : V ≃+ V where
  toFun := frameRight (t : D)
  invFun := frameRight (↑t⁻¹ : D)
  left_inv x := by rw [← frameRight_mul, t.mul_inv]; simp [frameRight]
  right_inv x := by rw [← frameRight_mul, t.inv_mul]; simp [frameRight]
  map_add' := frameRight_add _

theorem framePair_add_left (x y z : V) :
    framePair σ a (x + y) z = framePair σ a x z + framePair σ a y z := by
  simp only [framePair, Prod.fst_add, Prod.snd_add, σ.apply_add, add_mul]
  abel

theorem framePair_add_right (x y z : V) :
    framePair σ a x (y + z) = framePair σ a x y + framePair σ a x z := by
  simp only [framePair, Prod.fst_add, Prod.snd_add, mul_add]
  abel

theorem framePair_right_left (t : D) (x y : V) :
    framePair σ a (frameRight t x) y = σ t * framePair σ a x y := by
  simp only [framePair, frameRight, σ.apply_mul, mul_add, mul_assoc]

theorem framePair_right_right (t : D) (x y : V) :
    framePair σ a x (frameRight t y) = framePair σ a x y * t := by
  simp only [framePair, frameRight, add_mul, mul_assoc]

/-- The fixed scalar-valued polar pairing. -/
def frameTracePolar (x y : V) : R := regularTrace R D (framePair σ a x y + framePair σ a y x)

/-- Pair the Hermitian value with the frequency by the regular trace. -/
def frameTraceValue (t : D) (x : V) : R := regularTrace R D (t * framePair σ a x x)

theorem frameTracePolar_add_left (x y z : V) :
    frameTracePolar σ a (x + y) z = frameTracePolar σ a x z + frameTracePolar σ a y z := by
  simp only [frameTracePolar, framePair_add_left, framePair_add_right, map_add]
  abel

theorem frameTracePolar_add_right (x y z : V) :
    frameTracePolar σ a x (y + z) = frameTracePolar σ a x y + frameTracePolar σ a x z := by
  simp only [frameTracePolar, framePair_add_left, framePair_add_right, map_add]
  abel

theorem frameTraceValue_add {t : D} (ht : σ t = t) (x y : V) :
    frameTraceValue σ a t (x + y) = frameTraceValue σ a t x + frameTraceValue σ a t y +
      frameTracePolar σ a x (frameRight t y) := by
  simp only [frameTraceValue, frameTracePolar, framePair_add_left, framePair_add_right,
    framePair_right_left, framePair_right_right, ht, mul_add, map_add]
  rw [regularTrace_mul_comm R D (framePair σ a x y) t]
  abel

theorem frameTraceValue_neg_inv (t : Dˣ) (ht : σ t = t) (x : V) :
    frameTraceValue σ a (-(↑t⁻¹ : D)) (frameRight t.val x) = -frameTraceValue σ a t x := by
  rw [frameTraceValue, framePair_right_left, framePair_right_right, ht, neg_mul,
    ← mul_assoc (↑t⁻¹ : D), t.inv_mul, one_mul, map_neg, regularTrace_mul_comm R D _ (t : D)]
  rfl

/-- Nondegenerate symmetric frequencies. -/
def symmetricFrequency := {t : Dˣ // σ t = t}

/-- The permutation of frequencies occurring under Fourier transformation. -/
def frequencyInversion : symmetricFrequency σ ≃ symmetricFrequency σ := by
  let e : symmetricFrequency σ → symmetricFrequency σ := fun t => by
    have he : σ.units t.val = t.val := Units.ext t.property
    refine ⟨-t.val⁻¹, ?_⟩
    change σ.linear (-(↑t.val⁻¹ : D)) = -(↑t.val⁻¹ : D)
    rw [map_neg]
    exact congrArg Neg.neg (congrArg Units.val ((σ.units_inv t.val).trans (congrArg Inv.inv he)))
  have he : Function.Involutive e := by
    intro t
    apply Subtype.ext
    change -(-t.val⁻¹)⁻¹ = t.val
    simp
  exact ⟨e, e, he, he⟩

theorem frequencyInversion_val (t : symmetricFrequency σ) :
    (frequencyInversion σ t).val = -t.val⁻¹ := rfl

theorem framePair_swap (ha : σ a = a) (x y : V) : σ (framePair σ a x y) = framePair σ a y x := by
  simp only [framePair, σ.apply_add, σ.apply_mul, σ.apply_apply, ha, mul_assoc]
  rw [add_comm (σ y.2.2 * x.2.1)]

section Nondegenerate

variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] [IsSimpleRing B] (τ : AlgebraInvolution K B) (d : B)

theorem frameTracePolar_eq_two_mul (hd : τ d = d) (x y : B × B × B) :
    frameTracePolar τ d x y = 2 * regularTrace K B (framePair τ d x y) := by
  rw [frameTracePolar, map_add, ← framePair_swap τ d hd x y, τ.regularTrace_apply_involution, two_mul]

/-- The polar pairing separates the rational triples when the diagonal
coefficient is a symmetric unit. -/
theorem frameTracePolar_separating (hd : τ d = d) (hu : IsUnit d) (x : B × B × B)
    (hx : ∀ y, frameTracePolar τ d x y = 0) : x = 0 := by
  have hz (y) : regularTrace K B (framePair τ d x y) = 0 := by
    have h := hx y
    rw [frameTracePolar_eq_two_mul τ d hd] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have h₁ : τ x.1 * d = 0 := by
    apply (regularTraceForm_nondegenerate K B).1
    intro z
    simpa [framePair] using hz (z, 0, 0)
  have h₂ : τ x.2.1 = 0 := by
    apply (regularTraceForm_nondegenerate K B).1
    intro z
    simpa [framePair] using hz (0, 0, z)
  have h₃ : τ x.2.2 = 0 := by
    apply (regularTraceForm_nondegenerate K B).1
    intro z
    simpa [framePair] using hz (0, z, 0)
  have h₀ : τ x.1 = 0 := hu.mul_right_cancel (by rw [h₁, zero_mul])
  exact Prod.ext (τ.involutive.injective (h₀.trans τ.apply_zero.symm))
    (Prod.ext (τ.involutive.injective (h₂.trans τ.apply_zero.symm))
      (τ.involutive.injective (h₃.trans τ.apply_zero.symm)))

end Nondegenerate

end Langlands.Global.WeilSiegel
