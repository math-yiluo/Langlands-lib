import Langlands.Endoscopy.GenericIntertwining.FrameScalars
import Langlands.Endoscopy.CoTempered.ArthurAdjoint
import Langlands.LocalFactor.SpectralConductorProof

/-! # Reflection of opposite Weil–Deligne factors from conductor data -/

noncomputable section
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor CoTempered.ReflectionAdjoint

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- A matrix test for reflection of the Euler factor at arbitrary complex
parameters. It concerns the inertia-fixed monodromy kernels. -/
theorem pairL_reflection {A B : Pair.{u,v} F E} {Φ : GeometricFrobenius F E}
    (h : ConjugateMatrices (WeilDeligne.kernelOperator A (inertia F E) Φ.val)
      (WeilDeligne.kernelOperator B (inertia F E) Φ.val)) (s : ℂ) :
    pairL F E B Φ (conj s) = conj (pairL F E A Φ s) := by
  let X := WeilDeligne.kernelOperator A (inertia F E) Φ.val
  let Y := WeilDeligne.kernelOperator B (inertia F E) Φ.val
  let q := residueCardinality F E
  change ((eulerPolynomial Y).eval (Complex.exp (-conj s * (Real.log q : ℂ))))⁻¹ =
    conj (((eulerPolynomial X).eval (Complex.exp (-s * (Real.log q : ℂ))))⁻¹)
  obtain ⟨n, b, c, he⟩ := h
  change LinearMap.toMatrix c c Y = (LinearMap.toMatrix b b X).map conj at he
  rw [map_inv₀, eulerPolynomial_eval, eulerPolynomial_eval, ← LinearMap.det_toMatrix c,
    ← LinearMap.det_toMatrix b, map_sub, map_sub, map_smul, map_smul,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, he, RingHom.map_det]
  congr 2
  ext i j
  simp [Matrix.one_apply, apply_ite conj, ← Complex.exp_conj]

open ConductorExponent

variable (C : Conventions.{u,v} F (base F)) (A : Pair.{u,v} F (base F))

/-- Spectral exponent, including the quotient correction and the chosen
additive character's conductor. -/
def fullExponent (C : Conventions.{u,v} F (base F)) (A : Pair.{u,v} F (base F))
    (P : Presentation.{u,v} F A.toFiniteRepresentation)
    (hs : Function.Surjective (Ramification.Padic.weilInertiaRestriction F P.extension)) : ℚ :=
  P.artinConductor hs + (WeilDeligne.conductorCorrection A (inertia F (base F)) : ℚ) +
    (additiveConductor F C.ψ : ℚ) * (A.rank : ℚ)

private theorem shift_quotient (s t : ℂ) :
    (quotientValue F (base F) A C.Φ (s + t) : ℂ) =
      (quotientValue F (base F) A C.Φ s : ℂ) * (baseCardinality F : ℂ) ^
        ((WeilDeligne.conductorCorrection A (inertia F (base F)) : ℂ) * -t) := by
  have hq : residueCardinality F (base F) = baseCardinality F := by
    unfold residueCardinality baseCardinality
    rw [SpectralConductor.residueCardinality_base]
  simp only [quotientValue, WeilDeligne.quotientCorrectionValue, spectralParameter_add,
    mul_pow, Units.val_mul, Units.val_pow_eq_pow_val, spectralParameter_eq_cpow, hq,
    Complex.cpow_nat_mul, mul_assoc]

/-- The ratio is independent of the spectral starting point and of the
constant epsilon value. In particular no root number comparison is needed. -/
theorem epsilon_shift_ratio (hA : A.toFiniteRepresentation.IsContinuous)
    (P : Presentation.{u,v} F A.toFiniteRepresentation)
    (hs : Function.Surjective (Ramification.Padic.weilInertiaRestriction F P.extension)) (s t : ℂ) :
    (conditionalEpsilonValue F C.e C.ε C.hε (base F) C.ψ C.μ.val A hA C.Φ (s + t) : ℂ) /
      (conditionalEpsilonValue F C.e C.ε C.hε (base F) C.ψ C.μ.val A hA C.Φ s : ℂ) =
      (baseCardinality F : ℂ) ^ (-(fullExponent C A P hs : ℂ) * t) := by
  have hq : (baseCardinality F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (baseCardinality_pos F).ne'
  have he := spectralConductor.{u,v} F C.e C.ε C.hε C.ψ C.μ.val A.toFiniteRepresentation hA P hs
  apply (div_eq_iff (Units.ne_zero _)).mpr
  simp only [conditionalEpsilonValue, Units.val_mul, show underlyingClass F (base F) A hA =
    baseClass F A.toFiniteRepresentation hA from rfl,
    shift_quotient C A, fullExponent, Rat.cast_add, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_mul]
  rw [he (s + t), he s, mul_add, Complex.cpow_add _ _ hq]
  have hsum (x y n : ℂ) : -(x + y + n) * t = -(x + n) * t + y * -t := by ring
  rw [hsum, Complex.cpow_add _ _ hq, show A.toFiniteRepresentation.rank = A.rank from rfl]
  ac_rfl

theorem ReflectedPair.of_conductors {B : Pair.{u,v} F (base F)}
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)
    (P : Presentation.{u,v} F A.toFiniteRepresentation)
    (Q : Presentation.{u,v} F B.toFiniteRepresentation)
    (hs : Function.Surjective (Ramification.Padic.weilInertiaRestriction F P.extension))
    (ht : Function.Surjective (Ramification.Padic.weilInertiaRestriction F Q.extension))
    (hf : ConjugateMatrices (WeilDeligne.kernelOperator A (inertia F (base F)) C.Φ.val)
      (WeilDeligne.kernelOperator B (inertia F (base F)) C.Φ.val))
    (he : fullExponent C A P hs = fullExponent C B Q ht) : ReflectedPair C A B hA hB where
  euler s := by rw [pairL_reflection (A := A) (B := B) (Φ := C.Φ) hf, Complex.norm_conj]
  epsilon s := by
    rw [epsilon_shift_ratio C B hB Q ht, epsilon_shift_ratio C A hA P hs, he]

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
