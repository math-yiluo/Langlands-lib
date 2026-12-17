import Langlands.GroupScheme.Examples.SU3RootReflection
import Langlands.GroupScheme.Examples.SU3RootHeisenbergComparison

/-! # Special unitary coordinates for the rank-one local coefficient

AGIKMS §2.7, pp. 56, 59–61. The central coordinate is the skew part
of the upper right entry of the quadratic root matrix.
-/

noncomputable section

namespace Langlands.Endoscopy.SU21

open Langlands.GroupScheme.SU3Root

universe u v

variable (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

/-- The additive group of the line `E₀`. -/
abbrev TraceZero := ↥(Parameters.traceZero ι)

theorem mem_traceZero_iff (x : E) : x ∈ Parameters.traceZero ι ↔ Algebra.trace F E x = 0 := by
  rw [← (algebraMap F E).injective.eq_iff, map_zero, algebraMap_trace]
  rfl

/-- The matrix group of determinant one preserving the printed Hermitian form. -/
def group : Subgroup (Matrix.GeneralLinearGroup (Fin 3) E) where
  carrier := {g | Matrix.GeneralLinearGroup.det g = 1 ∧ PreservesForm ι (g : Mat)}
  one_mem' := by
    refine ⟨map_one _, ?_⟩
    change conjugateTranspose ι (1 : Mat) * gram E * 1 = gram E
    rw [conjugateTranspose, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one,
      one_mul, mul_one]
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_mul, ha, hb, one_mul], ?_⟩
    change conjugateTranspose ι ((a : Mat) * (b : Mat)) * gram E * ((a : Mat) * (b : Mat)) = _
    unfold PreservesForm conjugateTranspose at *
    rw [Matrix.map_mul, Matrix.transpose_mul, ← mul_assoc _ (a : Mat),
      mul_assoc _ _ (gram E), mul_assoc _ _ (a : Mat), ha', hb']
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by rw [map_inv, ha, inv_one], ?_⟩
    have h : conjugateTranspose ι (↑a⁻¹ : Mat) * conjugateTranspose ι (a : Mat) = 1 := by
      unfold conjugateTranspose
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
    change conjugateTranspose ι (↑a⁻¹ : Mat) * gram E * (↑a⁻¹ : Mat) = gram E
    calc
      _ = conjugateTranspose ι (↑a⁻¹ : Mat) *
          (conjugateTranspose ι (a : Mat) * gram E * (a : Mat)) * (↑a⁻¹ : Mat) := by
            rw [show conjugateTranspose ι (a : Mat) * gram E * (a : Mat) = gram E from ha']
      _ = gram E := by
        rw [mul_assoc, mul_assoc _ (a : Mat), Units.mul_inv, mul_one, ← mul_assoc, h, one_mul]

/-- The Langlands–Shelstad representative. -/
def w : group F E := ⟨weylElement, weylElement_det, weylElement_preservesForm ι⟩

@[simp] theorem w_inv : (w F E)⁻¹ = w F E := rfl

theorem w_pinned : ((w F E).val : Mat) =
    !![0, 1, 0; -1, 0, 0; 0, 0, 1] * !![1, 0, 0; 0, 0, 1; 0, -1, 0] *
      !![0, 1, 0; -1, 0, 0; 0, 0, 1] := by
  change gram E = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, Matrix.mul_apply, Fin.sum_univ_three]

/-- The diagonal torus `diag(a, ā/a, 1/ā)`. -/
def m (a : Eˣ) : group F E := ⟨diagonal ι a, diagonal_det ι a, diagonal_preservesForm ι a⟩

variable {F E}

theorem bar_traceZero (c : TraceZero F E) : σ (c : E) = -c.val := by
  have h : c.val + σ c.val = 0 := c.property
  exact neg_eq_of_add_eq_zero_right h |>.symm

variable [CharZero E]

/-- The upper right entry of `n(b,c)`. -/
def pivot (b : E) (c : TraceZero F E) : E := b * σ b / 2 + c.val

/-- The centered chart in the quadratic root group. -/
def parameter (b : E) (c : TraceZero F E) : rationalParameters F E :=
  ⟨(b, pivot b c), by
    change pivot b c + σ (pivot b c) = b * σ b
    simp only [pivot, map_add, map_div₀, map_mul, map_ofNat, conjugation_involutive F E b,
      bar_traceZero]
    ring⟩

/-- The central correction in the group law. -/
def skew (F : Type u) [Field F] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra.IsSeparable F E] (b d : E) : TraceZero F E :=
  ⟨(b * conjugation F E d - conjugation F E b * d) / 2, by
    rw [Parameters.mem_traceZero, fieldInvolution_bar, map_div₀, map_sub, map_mul, map_mul,
      map_ofNat, conjugation_involutive F E b, conjugation_involutive F E d]
    ring⟩

/-- The unipotent matrix with entries `b`, `b * σ b / 2 + c`, `σ b`. -/
def n (b : E) (c : TraceZero F E) : group F E :=
  ⟨Parameters.embedding ι (parameter b c), Parameters.embedding_det _,
    Parameters.matrix_preservesForm _⟩

theorem n_entries (b : E) (c : TraceZero F E) :
    ((n b c).val : Mat) = !![1, b, pivot b c; 0, 1, σ b; 0, 0, 1] := rfl

theorem n_mul (b d : E) (c e : TraceZero F E) :
    n b c * n d e = n (b + d) (c + e + skew F b d) := by
  apply Subtype.ext
  change Parameters.embedding ι (parameter b c) * Parameters.embedding ι (parameter d e) =
    Parameters.embedding ι _
  rw [← map_mul]
  apply congrArg (Parameters.embedding ι)
  apply Parameters.ext
  · rfl
  · change pivot b c + pivot d e + b * σ d = pivot (b + d) (c + e + skew F b d)
    simp only [pivot, AddSubgroup.coe_add, skew, map_add]
    ring

/-- Projection to the skew line in the decomposition `E = F ⊕ E₀`. -/
def skewPart (F : Type u) [Field F] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra.IsSeparable F E] (z : E) : TraceZero F E :=
  ⟨(z - conjugation F E z) / 2, by
    rw [Parameters.mem_traceZero, fieldInvolution_bar, map_div₀, map_sub, map_ofNat,
      conjugation_involutive F E z]
    ring⟩

/-- The pairing on `E₀`, written in `F` using the half trace. -/
def beta (c e : TraceZero F E) : F := Algebra.trace F E (c.val * e.val) / 2

theorem beta_val (c e : TraceZero F E) : algebraMap F E (beta c e) = c.val * e.val := by
  rw [beta, map_div₀, algebraMap_trace, map_ofNat, map_mul, bar_traceZero, bar_traceZero]
  ring

theorem pivot_ne_zero (x : Eˣ) (y : TraceZero F E) : pivot (x : E) y ≠ 0 := by
  intro h
  have heq : pivot (x : E) y + σ (pivot (x : E) y) = (x : E) * σ (x : E) :=
    (parameter (x : E) y).equation
  rw [h, map_zero, add_zero] at heq
  exact mul_ne_zero x.ne_zero ((map_ne_zero_iff σ (σ).injective).mpr x.ne_zero) heq.symm

/-- The centered coordinates parametrize the entire quadratic root group. -/
def chart (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E] :
    E × TraceZero F E ≃ rationalParameters F E where
  toFun p := parameter p.1 p.2
  invFun p := (p.first, skewPart F p.second)
  left_inv := by
    rintro ⟨b,c⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    change (pivot b c - conjugation F E (pivot b c)) / 2 = c.val
    simp only [pivot, map_add, map_div₀, map_ofNat, map_mul, conjugation_involutive F E b,
      bar_traceZero]
    ring
  right_inv p := by
    refine Parameters.ext rfl ?_
    change p.first * conjugation F E p.first / 2 + (p.second - conjugation F E p.second) / 2 = _
    have h : p.second + conjugation F E p.second = p.first * conjugation F E p.first := p.equation
    rw [← h]
    ring

theorem upper_iff (g : group F E) : IsUpperUnipotent (g.val : Mat) ↔
    ∃ (b : E) (c : TraceZero F E), n b c = g := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (Parameters.mem_range_embedding (c := ι) g.val).mpr ⟨h, g.property.2⟩
    obtain ⟨⟨b,c⟩, rfl⟩ := (chart F E).surjective p
    exact ⟨b,c,Subtype.ext hp⟩
  · rintro ⟨b,c,rfl⟩
    exact Parameters.matrix_upperUnipotent (parameter b c)

end Langlands.Endoscopy.SU21
