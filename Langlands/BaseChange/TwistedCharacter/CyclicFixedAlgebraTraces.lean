import Langlands.BaseChange.TwistedCharacter.CyclicFixedAlgebraTori
import Langlands.Algebra.CentralSimpleTraceFunctional

/-! # Matrix traces on the factors of a commutant and of a twisted fixed algebra

Let `E/F` be cyclic of degree `l` with generator `σ`, let `δ ∈ GL_n(E)` have cyclic norm
conjugate by `a` to a semisimple `x ∈ GL_n(F)`, and let `e_A` identify the commutant of `x`
with `∏ᵢ M_{dᵢ}(Kᵢ)`. The twisted fixed algebra `T` of `δ` is the product of its factors `Bᵢ`
paired with the factors of the commutant through the centres.

The matrix trace of `M_n(F)` on the factor `i` of the commutant and the functional
`[E:F]⁻¹ Tr_{E/F} ∘ tr` of `M_n(E)` on the factor `Bᵢ` of `T` vanish on commutators, and they
agree on the centre `Kᵢ`: a central element of `T` and the central element of the commutant
paired with it have the same matrix trace (`trace_center_eq`). Hence both are
`X ↦ Tr_{Kᵢ/F}(cᵢ · Trd X)` for one constant `cᵢ ∈ Kᵢ` (`trace_commutant_eq_sum`,
`trace_twistedFixed_eq_sum`), and `cᵢ ≠ 0` because the trace of a nonzero idempotent matrix is
nonzero in characteristic zero. -/

noncomputable section

open scoped TensorProduct
open Module Langlands.Algebra Langlands.CentralSimple

namespace Langlands.BaseChange

universe v

section PairedFactor

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Algebra F (K i)] {d : ι → ℕ}
  {A : Type*} [Ring A] [Algebra F A]
  (c : Subalgebra.center F A ≃ₐ[F] Subalgebra.center F (MatrixProduct K d))

omit [Fintype ι] in
/-- The scalar `k` in the paired factor `i` is the central element paired with the scalar `k`
in the factor `i` of `∏ᵢ M_{dᵢ}(Kᵢ)`. -/
theorem pairedFactorRingEquiv_symm_single_algebraMap [Fintype ι] (i : ι) (k : K i) :
    (pairedFactorRingEquiv c).symm (Pi.single i (algebraMap (K i) (PairedFactor c i) k)) =
      (c.symm (matrixFactorScalar F i k) : A) := by
  apply (pairedFactorRingEquiv c).injective
  rw [RingEquiv.apply_symm_apply]
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hj]
    have h0 : (matrixFactorScalar F j 1 * matrixFactorScalar F i k *
        matrixFactorScalar F j 1 : Subalgebra.center F (MatrixProduct K d)) = 0 := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, matrixFactorScalar_val, ZeroMemClass.coe_zero]
      funext m
      simp only [Pi.mul_apply, Pi.zero_apply]
      by_cases hm : m = j
      · subst hm
        rw [Pi.single_eq_of_ne hj, mul_zero, zero_mul]
      · rw [Pi.single_eq_of_ne hm, zero_mul, zero_mul]
    apply Subtype.ext
    rw [pairedFactorRingEquiv_apply_val]
    symm
    change (c.symm (matrixFactorScalar F j 1) : A) * (c.symm (matrixFactorScalar F i k) : A) *
      (c.symm (matrixFactorScalar F j 1) : A) = 0
    rw [← Subalgebra.coe_mul, ← Subalgebra.coe_mul, ← map_mul, ← map_mul, h0, map_zero,
      ZeroMemClass.coe_zero]

end PairedFactor

section Twisted

variable {F : Type v} [Field F] {E : Type} [Field E] [Algebra F E] {n l : ℕ} {σ : E ≃ₐ[F] E}
  (hσ : IsCyclicAlgebra σ l) (δ : GeneralLinear n E) (x : GeneralLinear n F)
  (a : GeneralLinear n E) (ha : a⁻¹ * cyclicNorm σ l δ * a = baseChange F E n x)
  (hx : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' x.val))

/-- A central element of the twisted fixed algebra and the central element of the commutant of
`x` paired with it have the same matrix trace. -/
theorem trace_center_eq
    (w : Subalgebra.center F (adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ))) :
    ((w : adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ)) : Matrix (Fin n) (Fin n) E).trace =
      algebraMap F E (((cyclicAssociatedCenterEquiv hσ δ x a ha hx w :
        Subalgebra.centralizer F {x.val}) : Matrix (Fin n) (Fin n) F).trace) := by
  have h := congrArg (fun t => (matrixCentralizerBaseChangeEquiv (E := E) x t).val)
    (cyclicAssociatedCenterEquiv_tmul hσ δ x a ha hx w)
  simp only [matrixCentralizerBaseChangeEquiv_tmul, one_smul,
    cyclicAssociatedCentralizerEquiv_tmul] at h
  rw [AddMonoidHom.map_trace (algebraMap F E), h, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type v} [∀ i, Field (K i)]
  [∀ i, Algebra F (K i)] {d : ι → ℕ}
  (eA : Subalgebra.centralizer F {x.val} ≃ₐ[F] MatrixProduct K d)

/-- The matrix trace on the commutant of `x`, in the coordinates `∏ᵢ M_{dᵢ}(Kᵢ)`. -/
def commutantTrace : MatrixProduct K d →ₗ[F] F :=
  Matrix.traceLinearMap (Fin n) F F ∘ₗ (Subalgebra.centralizer F {x.val}).val.toLinearMap ∘ₗ
    eA.symm.toLinearMap

omit [Fintype ι] [DecidableEq ι] in
theorem commutantTrace_apply (X : MatrixProduct K d) :
    commutantTrace x eA X =
      ((eA.symm X : Subalgebra.centralizer F {x.val}) : Matrix (Fin n) (Fin n) F).trace :=
  rfl

/-- The matrix trace on the factor `i` of the commutant of `x`. -/
def commutantFactorTrace (i : ι) : Matrix (Fin (d i)) (Fin (d i)) (K i) →ₗ[F] F :=
  commutantTrace x eA ∘ₗ LinearMap.single F (fun i => Matrix (Fin (d i)) (Fin (d i)) (K i)) i

/-- The functional `[E:F]⁻¹ Tr_{E/F} ∘ tr` on the twisted fixed algebra, in the coordinates
of its paired factors. -/
def twistedFixedTrace :
    (∀ i, TwistedFixedFactor hσ δ x a ha hx eA i) →ₗ[F] F :=
  (finrank F E : F)⁻¹ • (Algebra.trace F E ∘ₗ Matrix.traceLinearMap (Fin n) F E ∘ₗ
    (adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ)).val.toLinearMap ∘ₗ
    (ULift.algEquiv (R := F)).toLinearMap ∘ₗ
    (pairedFactorAlgEquiv (liftedFixedCenterEquiv hσ δ x a ha hx eA)).symm.toLinearMap)

omit [Fintype ι] in
theorem twistedFixedTrace_apply [Fintype ι] (Y : ∀ i, TwistedFixedFactor hσ δ x a ha hx eA i) :
    twistedFixedTrace hσ δ x a ha hx eA Y = (finrank F E : F)⁻¹ * Algebra.trace F E
      ((((pairedFactorAlgEquiv (liftedFixedCenterEquiv hσ δ x a ha hx eA)).symm Y).down :
        adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ)) : Matrix (Fin n) (Fin n) E).trace :=
  rfl

omit [Fintype ι] in
/-- The functional `twistedFixedTrace` evaluated at the paired-factor coordinates of an element
of the twisted fixed algebra. -/
theorem twistedFixedTrace_pairedFactorAlgEquiv [Fintype ι]
    (Y : adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ)) :
    twistedFixedTrace hσ δ x a ha hx eA
        (pairedFactorAlgEquiv (liftedFixedCenterEquiv hσ δ x a ha hx eA) (ULift.up Y)) =
      (finrank F E : F)⁻¹ * Algebra.trace F E (Y : Matrix (Fin n) (Fin n) E).trace := by
  rw [twistedFixedTrace_apply, AlgEquiv.symm_apply_apply]

/-- The functional `[E:F]⁻¹ Tr_{E/F} ∘ tr` on the paired factor `i` of the twisted fixed
algebra. -/
def twistedFactorTrace (i : ι) : TwistedFixedFactor hσ δ x a ha hx eA i →ₗ[F] F :=
  twistedFixedTrace hσ δ x a ha hx eA ∘ₗ
    LinearMap.single F (fun i => TwistedFixedFactor hσ δ x a ha hx eA i) i

omit [Fintype ι] in
theorem commutantFactorTrace_mul_comm (i : ι) (X Y : Matrix (Fin (d i)) (Fin (d i)) (K i)) :
    commutantFactorTrace x eA i (X * Y) = commutantFactorTrace x eA i (Y * X) := by
  simp only [commutantFactorTrace, LinearMap.comp_apply, LinearMap.coe_single,
    commutantTrace_apply]
  rw [Pi.single_mul, Pi.single_mul, map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
    Matrix.trace_mul_comm]

theorem twistedFixedTrace_mul_comm (Y Z : ∀ i, TwistedFixedFactor hσ δ x a ha hx eA i) :
    twistedFixedTrace hσ δ x a ha hx eA (Y * Z) = twistedFixedTrace hσ δ x a ha hx eA (Z * Y) := by
  rw [twistedFixedTrace_apply, twistedFixedTrace_apply, map_mul, map_mul, ULift.mul_down,
    ULift.mul_down, Subalgebra.coe_mul, Subalgebra.coe_mul, Matrix.trace_mul_comm]

theorem twistedFactorTrace_mul_comm (i : ι) (X Y : TwistedFixedFactor hσ δ x a ha hx eA i) :
    twistedFactorTrace hσ δ x a ha hx eA i (X * Y) =
      twistedFactorTrace hσ δ x a ha hx eA i (Y * X) := by
  calc twistedFactorTrace hσ δ x a ha hx eA i (X * Y)
      = twistedFixedTrace hσ δ x a ha hx eA (Pi.single i X * Pi.single i Y) :=
        congrArg (twistedFixedTrace hσ δ x a ha hx eA) (Pi.single_mul i X Y)
    _ = twistedFixedTrace hσ δ x a ha hx eA (Pi.single i Y * Pi.single i X) :=
        twistedFixedTrace_mul_comm hσ δ x a ha hx eA _ _
    _ = twistedFactorTrace hσ δ x a ha hx eA i (Y * X) :=
        (congrArg (twistedFixedTrace hσ δ x a ha hx eA) (Pi.single_mul i Y X)).symm

/-- The two functionals agree on the centres `Kᵢ`. -/
theorem commutantFactorTrace_algebraMap [CharZero F] (i : ι) (k : K i) :
    commutantFactorTrace x eA i (algebraMap (K i) _ k) =
      twistedFactorTrace hσ δ x a ha hx eA i (algebraMap (K i) _ k) := by
  have hl : (finrank F E : F) ≠ 0 := by
    have : Module.Finite F E := hσ.1
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  set c := liftedFixedCenterEquiv hσ δ x a ha hx eA
  simp only [twistedFactorTrace, LinearMap.comp_apply, LinearMap.coe_single,
    twistedFixedTrace_apply]
  rw [show (pairedFactorAlgEquiv c).symm (Pi.single i (algebraMap (K i) _ k)) =
      (c.symm (matrixFactorScalar F i k) : LiftedTwistedFixed σ δ) from
    pairedFactorRingEquiv_symm_single_algebraMap c i k]
  set w : Subalgebra.center F (adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ)) :=
    centerAlgEquiv ULift.algEquiv (c.symm (matrixFactorScalar F i k))
  have hw : ((c.symm (matrixFactorScalar F i k) : LiftedTwistedFixed σ δ)).down =
      (w : adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ)) := rfl
  have hcw : (cyclicAssociatedCenterEquiv hσ δ x a ha hx w : Subalgebra.centralizer F {x.val}) =
      eA.symm ((matrixFactorScalar (d := d) F i k : Subalgebra.center F (MatrixProduct K d)) :
        MatrixProduct K d) := by
    have h1 : c (c.symm (matrixFactorScalar F i k)) = matrixFactorScalar F i k :=
      c.apply_symm_apply _
    change (centerAlgEquiv eA) (cyclicAssociatedCenterEquiv hσ δ x a ha hx w) = _ at h1
    rw [← h1]
    exact (eA.symm_apply_apply _).symm
  rw [hw, trace_center_eq hσ δ x a ha hx w, hcw, Algebra.trace_algebraMap, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  simp only [commutantFactorTrace, LinearMap.comp_apply, LinearMap.coe_single,
    commutantTrace_apply, matrixFactorScalar_val]
  rfl

variable [CharZero F] [∀ i, FiniteDimensional F (K i)] [∀ i, Algebra.IsSeparable F (K i)]
  [∀ i, NeZero (d i)]

/-- The constant `cᵢ ∈ Kᵢ` with `tr = Tr_{Kᵢ/F}(cᵢ · Trd)` on the factor `i` of the
commutant. -/
def commutantFactorConstant (i : ι) : K i :=
  traceFunctionalConstant F (K i) (Matrix (Fin (d i)) (Fin (d i)) (K i))
    (commutantFactorTrace x eA i)

omit [Fintype ι] [DecidableEq ι] [∀ i, NeZero (d i)] in
theorem reducedDegree_matrix_fin (i : ι) :
    reducedDegree (K i) (Matrix (Fin (d i)) (Fin (d i)) (K i)) = d i := by
  rw [reducedDegree, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one]
  exact Nat.sqrt_eq (d i)

omit [Fintype ι] in
/-- The matrix trace on the factor `i` of the commutant is `Tr_{Kᵢ/F}(cᵢ · Trd)`. -/
theorem commutantFactorTrace_eq (i : ι) (X : Matrix (Fin (d i)) (Fin (d i)) (K i)) :
    commutantFactorTrace x eA i X =
      Algebra.trace F (K i) (commutantFactorConstant x eA i * reducedTraceLinear (K i) _ X) := by
  have : CharZero (K i) := charZero_of_injective_algebraMap (algebraMap F (K i)).injective
  exact eq_trace_mul_reducedTrace F (K i) _ _ (commutantFactorTrace_mul_comm x eA i) X

/-- The matrix trace on the commutant of `x` is `∑ᵢ Tr_{Kᵢ/F}(cᵢ · Trd Xᵢ)`. -/
theorem commutantTrace_eq_sum (X : MatrixProduct K d) :
    commutantTrace x eA X = ∑ i, Algebra.trace F (K i)
      (commutantFactorConstant x eA i * reducedTraceLinear (K i) _ (X i)) := by
  conv_lhs => rw [← Finset.univ_sum_single X]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => commutantFactorTrace_eq x eA i (X i)

/-- The functional `[E:F]⁻¹ Tr_{E/F} ∘ tr` on the paired factor `i` of the twisted fixed
algebra is `Tr_{Kᵢ/F}(cᵢ · Trd)`, with the constant `cᵢ` of the commutant. -/
theorem twistedFactorTrace_eq (i : ι) (Y : TwistedFixedFactor hσ δ x a ha hx eA i) :
    twistedFactorTrace hσ δ x a ha hx eA i Y =
      Algebra.trace F (K i) (commutantFactorConstant x eA i * reducedTraceLinear (K i) _ Y) := by
  have : CharZero (K i) := charZero_of_injective_algebraMap (algebraMap F (K i)).injective
  rw [eq_trace_mul_reducedTrace F (K i) _ _ (twistedFactorTrace_mul_comm hσ δ x a ha hx eA i) Y]
  congr 2
  exact (traceFunctionalConstant_congr F (K i) _ _ _
    ((reducedDegree_matrix_fin (K := K) i).trans (reducedDegree_twistedFixedFactor hσ δ x a ha hx eA i).symm)
    (commutantFactorTrace_algebraMap hσ δ x a ha hx eA i)).symm

/-- The functional `[E:F]⁻¹ Tr_{E/F} ∘ tr` on the twisted fixed algebra is
`∑ᵢ Tr_{Kᵢ/F}(cᵢ · Trd Yᵢ)`. -/
theorem twistedFixedTrace_eq_sum (Y : ∀ i, TwistedFixedFactor hσ δ x a ha hx eA i) :
    twistedFixedTrace hσ δ x a ha hx eA Y = ∑ i, Algebra.trace F (K i)
      (commutantFactorConstant x eA i * reducedTraceLinear (K i) _ (Y i)) := by
  calc twistedFixedTrace hσ δ x a ha hx eA Y
      = twistedFixedTrace hσ δ x a ha hx eA (∑ i, Pi.single i (Y i)) :=
        congrArg _ (Finset.univ_sum_single Y).symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => twistedFactorTrace_eq hσ δ x a ha hx eA i (Y i)

omit [Fintype ι] in
/-- The constants `cᵢ` are nonzero: `tr` of the nonzero idempotent `e_A⁻¹(1ᵢ)` is nonzero in
characteristic zero. -/
theorem commutantFactorConstant_ne_zero (i : ι) : commutantFactorConstant x eA i ≠ 0 := by
  intro h0
  have h1 := commutantFactorTrace_eq x eA i 1
  rw [h0, zero_mul, map_zero] at h1
  set P : Matrix (Fin n) (Fin n) F :=
    ((eA.symm (Pi.single i 1) : Subalgebra.centralizer F {x.val}) : Matrix (Fin n) (Fin n) F)
  have hP : IsIdempotentElem P := by
    have : IsIdempotentElem (Pi.single i 1 : MatrixProduct K d) := by
      rw [IsIdempotentElem, ← Pi.single_mul, one_mul]
    exact (this.map eA.symm).map (Subalgebra.centralizer F {x.val}).val
  have hP0 : P ≠ 0 := by
    intro hP0
    have : (Pi.single i 1 : MatrixProduct K d) = 0 := by
      apply eA.symm.injective
      rw [map_zero]
      exact Subtype.ext hP0
    have h := congrFun this i
    rw [Pi.single_eq_same, Pi.zero_apply] at h
    exact one_ne_zero h
  have hL : IsIdempotentElem (Matrix.toLin' P) := hP.map Matrix.toLinAlgEquiv'
  have htr : LinearMap.trace F _ (Matrix.toLin' P) = 0 := by
    rw [Matrix.trace_toLin'_eq]
    exact h1
  rw [LinearMap.IsIdempotentElem.trace_eq_zero_iff hL] at htr
  exact hP0 (Matrix.toLin'.injective (htr.trans (map_zero _).symm))

end Twisted

end Langlands.BaseChange
