import Langlands.Endoscopy.SU21.Coordinates

/-! # The special unitary change of coordinates on the open cell

AGIKMS §2.7, p. 61. These are pointwise identities before changing measures.
-/

noncomputable section
namespace Langlands.Endoscopy.SU21

open Langlands.GroupScheme.SU3Root

universe u v
variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]

/-- The pivot as a unit for `x ≠ 0`. -/
def pivotUnit (x : Eˣ) (y : TraceZero F E) : Eˣ :=
  Units.mk0 (pivot (x : E) y) (pivot_ne_zero x y)

/-- The element `z = 1 + y` in the change of variables. -/
def shiftUnit (y : TraceZero F E) : Eˣ :=
  Units.mk0 (1 + y.val) (by
    intro h
    have h' := congrArg (conjugation F E) h
    rw [map_add, map_one, bar_traceZero, map_zero] at h'
    apply two_ne_zero (α := E)
    linear_combination h + h')

/-- Multiplication of the central coordinate by `x x̄ / 2`. -/
def scaleLine (x : Eˣ) (y : TraceZero F E) : TraceZero F E :=
  ⟨(x : E) * conjugation F E (x : E) / 2 * y.val, by
    rw [Parameters.mem_traceZero, fieldInvolution_bar, map_mul, map_div₀, map_mul, map_ofNat,
      conjugation_involutive F E (x : E), bar_traceZero]
    ring⟩

/-- The substitution in the outer multiplicative coordinate, with `y` fixed. -/
def substUnit (x : Eˣ) (y : TraceZero F E) : Eˣ :=
  -(Units.mk0 2 two_ne_zero) / barUnit (fieldInvolution F E) (x * shiftUnit y)

/-- The torus coordinate after both substitutions. -/
def finalTorus (x : Eˣ) (y : TraceZero F E) : Eˣ :=
  x * barUnit (fieldInvolution F E) x * shiftUnit y / Units.mk0 2 two_ne_zero

/-- The Bruhat identity with the actual upper factor and the two pointwise substitutions. -/
def BruhatStatement (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E] : Prop :=
  ∀ (x : Eˣ) (y : TraceZero F E),
    let σ := conjugation F E
    let a := pivotUnit x y
    let t := (barUnit (fieldInvolution F E) a)⁻¹
    let Y := skewPart F (-y.val / ((a : E) * σ (a : E)))
    let X := substUnit x y
    let A := pivotUnit X (scaleLine X y)
    (Y.val = -y.val / ((a : E) * σ (a : E))) ∧
    (∃ (b : E) (c : TraceZero F E),
      ((m F E t * n b c).val : Matrix (Fin 3) (Fin 3) E) =
        !![(σ (a : E))⁻¹, -(a : E)⁻¹ * (x : E), 1;
          0, (a : E)⁻¹ * σ (a : E), -σ (x : E); 0, 0, (a : E)] ∧
      (w F E)⁻¹ * n (x : E) y * (w F E)⁻¹ =
        m F E t * n b c * (w F E)⁻¹ * n (-(x : E) / (a : E)) Y) ∧
    (barUnit (fieldInvolution F E) A)⁻¹ = finalTorus x y ∧
    -(X : E) / (A : E) = (x : E) ∧
    -(scaleLine X y).val / ((A : E) * σ (A : E)) = -(scaleLine x y).val

end Langlands.Endoscopy.SU21
