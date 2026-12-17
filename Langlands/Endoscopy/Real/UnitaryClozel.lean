import Langlands.Endoscopy.Real.UnitaryBaseChange
import Langlands.TraceFormula.TwistedOrbital
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.Separable

/-! The compact normalization of real base change and its transport to quasi-split U(N). -/

noncomputable section

namespace Langlands.Endoscopy.Real.Unitary
open BaseChange Parameter Shimura.KottwitzDual TraceFormula MeasureTheory

universe w u
variable {N : ℕ}

/-- Conjugation for the compact real form, before the inner change of involution. -/
def compactTwist (N : ℕ) : ComplexGL N →* ComplexGL N :=
  (transposeInv N ℂ).comp (entrywiseAut Complex.conjAe N).toMonoidHom

theorem twistGL_inner (g : ComplexGL N) :
    twistGL N g = signedAntidiagonalUnit N ℂ * compactTwist N g *
      (signedAntidiagonalUnit N ℂ)⁻¹ := rfl

theorem compactTwist_signed (N : ℕ) :
    compactTwist N (signedAntidiagonalUnit N ℂ) = signedAntidiagonalUnit N ℂ := by
  change transposeInv N ℂ (entrywiseAut Complex.conjAe N _) = _
  rw [entrywiseAut_signedAntidiagonal, transposeInv_signedAntidiagonalUnit]

theorem inner_norm (N : ℕ) :
    (signedAntidiagonalUnit N ℂ * compactTwist N (signedAntidiagonalUnit N ℂ)).val =
      Matrix.scalar (Fin N) ((-1 : ℂ) ^ (N - 1)) := by
  rw [compactTwist_signed]
  exact signedAntidiagonal_mul_self N ℂ

/-- For the compact real packet the highest weight is half the angular weight minus ρ. -/
def compactWeight (m : Fin N → ℤ) (i : Fin N) : ℤ :=
  (m i - ((N - 1 : ℕ) : ℤ)) / 2 + i.val

theorem compactWeight_eq {s : USection N} {m : Fin N → ℤ} (h : HasWeights s m) (i : Fin N) :
    2 * compactWeight m i + ((N - 1 : ℕ) : ℤ) - 2 * i.val = m i := by
  obtain ⟨k, hk⟩ := h.2.1 i
  unfold compactWeight
  omega

/-- Compact central character at Φ τ(Φ). -/
def compactFactor (m : Fin N → ℤ) : ℂˣ :=
  ((-1 : ℂˣ) ^ (N - 1)) ^ (∑ i, compactWeight m i)

theorem compactFactor_square (m : Fin N → ℤ) : (compactFactor m : ℂ) ^ 2 = 1 := by
  have h : compactFactor m ^ 2 = 1 := by
    unfold compactFactor
    rw [sq, ← mul_zpow, ← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow, one_zpow]
  exact congrArg Units.val h

/-- The correction can select a different extension even when the square is one. -/
theorem compactFactor_two : compactFactor ![3, -1] = -1 := by
  norm_num [compactFactor, compactWeight, Fin.sum_univ_two]

/-- The character sign for signature (⌈N/2⌉, ⌊N/2⌋). -/
def clozelSign (N : ℕ) : ℂ := (-1) ^ (N / 2 * (N - N / 2))

theorem clozelSign_square (N : ℕ) : clozelSign N * clozelSign N = 1 := by
  unfold clozelSign
  rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- Alternant for weights `a`, including the descending staircase. -/
def alternant (a : Fin N → ℤ) (t : Fin N → ℂ) : ℂ :=
  Matrix.det (fun i j : Fin N => t i ^ (a j + ((N - 1 - j.val : ℕ) : ℤ)))

variable {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- A copy of the compact derived type of highest weight `m`, specified by its
character on the diagonal torus of SU(N), with the Weyl denominator cleared. -/
def IsMinimalType (ρ : Representation ℂ (ComplexGL N) V) (m : Fin N → ℤ)
    (W : Submodule ℂ V) : Prop :=
  W ≠ ⊥ ∧ FiniteDimensional ℂ W ∧
  ∀ k : ComplexGL N, compactTwist N k = k → k.val.det = 1 →
    ∃ h : ∀ v ∈ W, ρ k v ∈ W, ∀ t : Fin N → ℂ, k.val = Matrix.diagonal t →
      LinearMap.trace ℂ W ((ρ k).restrict h) * alternant 0 t = alternant m t

/-- Inputs for the operator in Clozel, Ch. 7. The central law is Lemma 7.1
at Φ τ(Φ), which is fixed by compact conjugation and central. -/
structure ClozelOperator (ρ : Representation ℂ (ComplexGL N) V) where
  m : Fin N → ℤ
  strict : StrictAnti m
  parity : ∀ i, Even (m i - ((N - 1 : ℕ) : ℤ))
  occurs : ∃ W, IsMinimalType ρ m W
  compact : V ≃ₗ[ℂ] V
  compact_involutive : Function.Involutive compact
  compact_intertwining : ∀ g v, compact (ρ g v) = ρ (compactTwist N g) (compact v)
  normalized : ∀ W, IsMinimalType ρ m W → ∀ v ∈ W, compact v = v
  central : ∀ v, ρ (signedAntidiagonalUnit N ℂ * compactTwist N (signedAntidiagonalUnit N ℂ)) v =
    ((compactFactor m : ℂ) ^ 2) • v

namespace ClozelOperator
variable {ρ : Representation ℂ (ComplexGL N) V} (C : ClozelOperator ρ)

/-- The uncorrected product Π(Φ) Aτ. -/
def raw : V →ₗ[ℂ] V := (ρ (signedAntidiagonalUnit N ℂ)).comp C.compact.toLinearMap

theorem raw_apply (v : V) : C.raw v = ρ (signedAntidiagonalUnit N ℂ) (C.compact v) := rfl

theorem raw_square (v : V) : C.raw (C.raw v) = ((compactFactor C.m : ℂ) ^ 2) • v := by
  rw [raw_apply, raw_apply, C.compact_intertwining, C.compact_involutive,
    ← Module.End.mul_apply, ← map_mul, C.central]

theorem raw_involutive : Function.Involutive C.raw := by
  intro v
  rw [C.raw_square, compactFactor_square, one_smul]

private def corrected : V →ₗ[ℂ] V := (compactFactor C.m : ℂ)⁻¹ • C.raw

private theorem corrected_square (v : V) : C.corrected (C.corrected v) = v := by
  change (compactFactor C.m : ℂ)⁻¹ • C.raw ((compactFactor C.m : ℂ)⁻¹ • C.raw v) = v
  rw [map_smul, C.raw_square, smul_smul, smul_smul, ← sq, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (compactFactor C.m).ne_zero), one_smul]

/-- The quasi-split operator, with the inverse compact central character. -/
def A : V ≃ₗ[ℂ] V where
  toLinearMap := C.corrected
  invFun := C.corrected
  left_inv := C.corrected_square
  right_inv := C.corrected_square

theorem A_apply (v : V) : C.A v =
    (compactFactor C.m : ℂ)⁻¹ • ρ (signedAntidiagonalUnit N ℂ) (C.compact v) := rfl

theorem A_on_minimal {W : Submodule ℂ V} (h : IsMinimalType ρ C.m W) {v : V} (hv : v ∈ W) :
    C.A v = (compactFactor C.m : ℂ)⁻¹ • ρ (signedAntidiagonalUnit N ℂ) v := by
  rw [C.A_apply, C.normalized W h v hv]

theorem involutive : Function.Involutive C.A := C.corrected_square

theorem intertwining (g : ComplexGL N) (v : V) :
    C.A (ρ g v) = ρ (twistGL N g) (C.A v) := by
  rw [A_apply, A_apply, C.compact_intertwining, map_smul,
    ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    twistGL_inner, inv_mul_cancel_right]

end ClozelOperator

/-- Twisted regular semisimplicity, tested on the square in the disconnected group. -/
def IsTwistRegular (x : ComplexGL N) : Prop :=
  (x * twistGL N x).val.charpoly.Separable

/-- Real representative of the stable norm, on the regular set. -/
def IsNorm (x : ComplexGL N) (y : groupU N) : Prop :=
  IsConj (x * twistGL N x) y.val

theorem twistedSquare_conj (x b : ComplexGL N) :
    twistedConj (twistGL N) b x * twistGL N (twistedConj (twistGL N) b x) =
      b⁻¹ * (x * twistGL N x) * b := by
  have h : twistGL N (twistGL N b) = b := glTwist_glTwist _ _ _ _
  simp only [twistedConj_apply, map_mul, map_inv, h]
  group

theorem isNorm_twistedConj (x b : ComplexGL N) (y : groupU N) :
    IsNorm (twistedConj (twistGL N) b x) y ↔ IsNorm x y := by
  unfold IsNorm
  rw [twistedSquare_conj]
  have hc : IsConj (x * twistGL N x) (b⁻¹ * (x * twistGL N x) * b) :=
    isConj_iff.mpr ⟨b⁻¹, by rw [inv_inv]⟩
  exact ⟨hc.trans, hc.symm.trans⟩

open scoped Classical in
/-- A representative, with an arbitrary default outside the image. -/
def normRep (x : ComplexGL N) : groupU N :=
  if h : ∃ y, IsNorm x y then h.choose else 1

theorem isNorm_normRep {x : ComplexGL N} (h : ∃ y, IsNorm x y) : IsNorm x (normRep x) := by
  rw [normRep, dite_eq_left h]
  exact h.choose_spec

/-- Pointwise input for a given base change and packet. `D` at `C.A` is the
twisted density with the operator on the right, `S i` the density of occurrence `i`.
Identification of these data as characters is external to this predicate. -/
def ClozelRegularIdentity {N : ℕ} {V : Type w} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (ComplexGL N) V} {Occ : Type u} [Fintype Occ] [Nonempty Occ]
    (d : Discrete N) (C : ClozelOperator ρ) (D : (V ≃ₗ[ℂ] V) → ComplexGL N → ℂ)
    (S : Occ → groupU N → ℂ) : Prop :=
  HasWeights d.param C.m ∧ ∀ x, IsTwistRegular x →
    (∃ y, IsNorm x y) ∧ ∀ y, IsNorm x y → D C.A x = clozelSign N * ∑ i, S i y

variable {ρ : Representation ℂ (ComplexGL N) V} {Occ : Type u} [Fintype Occ] [Nonempty Occ]
  {d : Discrete N} {C : ClozelOperator ρ} {D : (V ≃ₗ[ℂ] V) → ComplexGL N → ℂ}
  {S : Occ → groupU N → ℂ}

theorem ClozelRegularIdentity.at_normRep (H : ClozelRegularIdentity d C D S)
    {x : ComplexGL N} (hx : IsTwistRegular x) :
    D C.A x = clozelSign N * ∑ i, S i (normRep x) :=
  (H.2 x hx).2 _ (isNorm_normRep (H.2 x hx).1)

/-- The pullback multiplied by a test function is integrable whenever the twisted
character multiplied by that test function is. -/
theorem ClozelRegularIdentity.integrable [MeasurableSpace (ComplexGL N)]
    (H : ClozelRegularIdentity d C D S) (μ : Measure (ComplexGL N))
    (f : ComplexGL N → ℂ) (hreg : ∀ᵐ x ∂μ, IsTwistRegular x)
    (hf : Integrable (fun x => f x * D C.A x) μ) :
    Integrable (fun x => f x * ∑ i, S i (normRep x)) μ := by
  apply (hf.const_mul (clozelSign N)).congr
  filter_upwards [hreg] with x hx
  rw [H.at_normRep hx, mul_left_comm, ← mul_assoc (clozelSign N), clozelSign_square, one_mul]

/-- On the GL side regularity almost everywhere suffices to pull the packet density back.
No geometric change of measures is used. -/
theorem ClozelRegularIdentity.integral [MeasurableSpace (ComplexGL N)]
    (H : ClozelRegularIdentity d C D S) (μ : Measure (ComplexGL N))
    (f : ComplexGL N → ℂ) (hreg : ∀ᵐ x ∂μ, IsTwistRegular x) :
    (∫ x, f x * D C.A x ∂μ) = clozelSign N * ∫ x, f x * ∑ i, S i (normRep x) ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hreg] with x hx
  rw [H.at_normRep hx, mul_left_comm]

/-- Conditional bridge to tested traces. The transfer condition is on the norm
pullback of the stable sum alone, with no operator or character sign. -/
theorem ClozelRegularIdentity.tested [MeasurableSpace (ComplexGL N)] [MeasurableSpace (groupU N)]
    (H : ClozelRegularIdentity d C D S) (μ : Measure (ComplexGL N)) (ν : Measure (groupU N))
    (f : ComplexGL N → ℂ) (h : groupU N → ℂ) (hreg : ∀ᵐ x ∂μ, IsTwistRegular x)
    (T : (V ≃ₗ[ℂ] V) → ℂ) (t : Occ → ℂ)
    (hGL : T C.A = ∫ x, f x * D C.A x ∂μ)
    (hf : Integrable (fun x => f x * D C.A x) μ)
    (hU : ∀ i, t i = ∫ y, h y * S i y ∂ν)
    (hint : ∀ i, Integrable (fun y => h y * S i y) ν)
    (hgeo : Integrable (fun x => f x * ∑ i, S i (normRep x)) μ →
      (∫ x, f x * ∑ i, S i (normRep x) ∂μ) = ∫ y, h y * ∑ i, S i y ∂ν) :
    T C.A = clozelSign N * ∑ i, t i := by
  rw [hGL, H.integral μ f hreg, hgeo (H.integrable μ f hreg hf)]
  simp only [Finset.mul_sum, integral_finsetSum _ (fun i _ => hint i), hU]

end Langlands.Endoscopy.Real.Unitary
