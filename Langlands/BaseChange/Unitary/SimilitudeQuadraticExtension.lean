import Langlands.BaseChange.Unitary.UnramifiedSimilitude
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.CyclicEtale

/-! # Extending a unitary similitude group by its own coefficient algebra -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

open Topology Langlands.Shimura
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

universe u v r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- A unitary matrix datum for which the coefficient algebra is itself the
quadratic cyclic scalar extension. -/
structure QuadraticUnitaryCoordinates (F : Type r) [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] (n : ℕ) where
  U : UnramifiedUnitaryDatum.{u,v} n
  [nonempty : Nonempty U.W]
  [algebra : ∀ w, Algebra F (U.B w)]
  [finiteOver : ∀ w, Module.Finite F (U.B w)]
  unramified (w : U.W) (a : F) : (U.localData w).discreteValuation (algebraMap F (U.B w) a) =
    (LocalFieldData.ofInstances F).discreteValuation a
  standard (w : U.W) (i j : Fin n) :
    ((U.J w).val i j : U.B w) = if i.rev = j then 1 else 0
  embedded : IsClosedEmbedding (algebraMap F U.Coefficients)
  σ : U.Coefficients ≃ₐ[F] U.Coefficients
  conjugation : σ.toRingEquiv = U.coefficientConjugation
  cyclic : IsCyclicAlgebra σ 2

namespace QuadraticUnitaryCoordinates

attribute [instance] nonempty algebra finiteOver

variable (Q : QuadraticUnitaryCoordinates.{u,v} F n)

/-- The extension is the product of the original coefficient fields. -/
abbrev extension : UnramifiedEtaleCoordinates F where
  I := Q.U.W
  B := Q.U.B
  localData := Q.U.localData
  unramified := Q.unramified

theorem σ_apply (a : Q.U.Coefficients) (w : Q.U.W) :
    Q.σ a w = Q.U.c w (a (Q.U.bar w)) := by
  change Q.σ.toRingEquiv a w = _
  rw [Q.conjugation]
  rfl

theorem σ_involutive : Function.Involutive Q.σ := by
  intro a
  funext w
  rw [Q.σ_apply, Q.σ_apply]
  exact Q.U.c_involutive a w

theorem continuous_σ : Continuous Q.σ := by
  apply continuous_pi
  intro w
  simp only [Q.σ_apply]
  exact (Q.U.continuous_c w).comp (continuous_apply _)

/-- The base similitude model. -/
abbrev base : SimilitudeModel F n where
  unitary := Q.U
  scalar := algebraMap F Q.U.Coefficients
  scalar_closedEmbedding := Q.embedded
  fixedCoefficients a := by
    rw [← Q.conjugation]
    exact ⟨Q.cyclic.2.2.2.2 a, by rintro ⟨x, rfl⟩; exact Q.σ.commutes x⟩
  standardForm := Q.standard

/-- The first coordinate indexes the two embeddings of the scalar algebra.
The upper involution exchanges them and conjugates the original coefficients. -/
abbrev double : UnramifiedUnitaryDatum n where
  W := Fin 2 × Q.U.W
  bar p := (p.1.rev, Q.U.bar p.2)
  bar_involutive p := Prod.ext (Fin.rev_rev _) (Q.U.bar_involutive _)
  B p := Q.U.B p.2
  localData p := Q.U.localData p.2
  c p := Q.U.c p.2
  continuous_c p := Q.U.continuous_c p.2
  continuous_c_symm p := Q.U.continuous_c_symm p.2
  c_involutive x p := by
    change Q.U.c p.2 (Q.U.c (Q.U.bar p.2) (x (p.1.rev.rev, Q.U.bar (Q.U.bar p.2)))) = x p
    rw [Fin.rev_rev]
    exact Q.U.c_involutive (fun w => x (p.1, w)) p.2
  unramified p hp := by
    have he : p.1.rev = p.1 := congrArg Prod.fst hp
    exact False.elim ((show ∀ i : Fin 2, i.rev ≠ i by decide) p.1 he)
  J p := Q.U.J p.2
  J_hermitian p := Q.U.J_hermitian p.2

/-- Regard a pair of coefficient tuples as one tuple on the two copies. -/
def flatten : (Fin 2 → Q.U.Coefficients) ≃+* Q.double.Coefficients where
  toFun x p := x p.1 p.2
  invFun x i w := x (i, w)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The two scalar embeddings are the identity and the nontrivial automorphism. -/
def upperScalar : Q.U.Coefficients →+* Q.double.Coefficients :=
  Q.flatten.toRingHom.comp (RingHom.pi fun i => (Q.σ ^ (i : Fin 2).val).toRingEquiv.toRingHom)

theorem upperScalar_zero (x : Q.U.Coefficients) (w : Q.U.W) :
    Q.upperScalar x (0, w) = x w := rfl

theorem upperScalar_one (x : Q.U.Coefficients) (w : Q.U.W) :
    Q.upperScalar x (1, w) = Q.σ x w := by
  change (Q.σ ^ (1 : ℕ)) x w = _
  rw [pow_one]

/-- The scalar extension on coefficients is diagonal in these coordinates. -/
def diagonal : Q.U.Coefficients →+* Q.double.Coefficients :=
  RingHom.pi fun p => Pi.evalRingHom _ p.2

/-- The first copy of the coefficients. -/
def first : Q.double.Coefficients →+* Q.U.Coefficients :=
  RingHom.pi fun w => Pi.evalRingHom _ (0, w)

theorem continuous_first : Continuous Q.first := continuous_pi fun w => continuous_apply (0, w)

/-- The upper similitude model. -/
abbrev upper : SimilitudeModel Q.extension.L n where
  unitary := Q.double
  scalar := Q.upperScalar
  scalar_closedEmbedding := by
    have h : Function.LeftInverse Q.first Q.upperScalar := fun _ => rfl
    apply h.isClosedEmbedding Q.continuous_first
    apply continuous_pi
    rintro ⟨i, w⟩
    fin_cases i
    · exact continuous_apply w
    · exact (continuous_apply w).comp Q.continuous_σ
  fixedCoefficients x := by
    constructor
    · intro h
      refine ⟨Q.first x, ?_⟩
      funext ⟨i, w⟩
      fin_cases i
      · rfl
      · change Q.upperScalar (Q.first x) (1, w) = x (1, w)
        rw [Q.upperScalar_one, Q.σ_apply]
        exact congrFun h (1, w)
    · rintro ⟨a, rfl⟩
      funext ⟨i, w⟩
      fin_cases i
      · change Q.U.c w (Q.upperScalar a (1, Q.U.bar w)) = a w
        rw [Q.upperScalar_one, ← Q.σ_apply, Q.σ_involutive a]
      · change Q.U.c w (a (Q.U.bar w)) = Q.upperScalar a (1, w)
        rw [Q.upperScalar_one, Q.σ_apply]
  standardForm p := Q.standard p.2

private theorem tensor_splitting (C : SimilitudeModel F n) (E : UnramifiedEtaleCoordinates F)
    (σ : E.L ≃ₐ[F] E.L) (hσ : IsCyclicAlgebra σ 2) (e : C.M ≃+* E.L)
    (he : ∀ a, e (C.scalar a) = algebraMap F E.L a) :
    letI := C.scalar.toAlgebra
    Module.finrank F C.M = 2 ∧ ∃ t : (E.L ⊗[F] C.M) ≃+* (Fin 2 → E.L),
      ∀ s m (i : Fin 2), t (s ⊗ₜ[F] m) i = (σ ^ i.val) s * e m := by
  let := C.scalar.toAlgebra
  let f : C.M ≃ₐ[F] E.L := { toRingEquiv := e, commutes' := he }
  refine ⟨f.toLinearEquiv.finrank_eq.trans hσ.2.1, ?_⟩
  refine ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : E.L ≃ₐ[F] E.L) f).toRingEquiv.trans
    ((Algebra.TensorProduct.comm F E.L E.L).toRingEquiv.trans hσ.cyclicTensorEquiv.toRingEquiv), ?_⟩
  intro s m i
  change e m * (σ ^ i.val) s = _
  exact mul_comm _ _

/-- The relative datum of degree two. Swapping the tensor factors before the
cyclic splitting makes the inclusion of the old coefficients diagonal. -/
abbrev datum : UnramifiedSimilitudeDatum F n where
  base := Q.base
  quadratic := (tensor_splitting Q.base Q.extension Q.σ Q.cyclic (RingEquiv.refl _) (fun _ => rfl)).1
  extension := Q.extension
  degree := 2
  generator := Q.σ
  cyclic := Q.cyclic
  upper := Q.upper
  coefficientExtend := Q.diagonal
  componentSource p := p.2
  componentExtend p := RingHom.id _
  coefficientExtend_apply _ _ := rfl
  coefficientExtend_closed := by
    have h : Function.LeftInverse Q.first Q.diagonal := fun _ => rfl
    exact h.isClosedEmbedding Q.continuous_first (continuous_pi fun p => continuous_apply p.2)
  coefficientExtend_conj _ := rfl
  coefficientExtend_scalar a := by
    funext ⟨i, w⟩
    change algebraMap F Q.U.Coefficients a w = (Q.σ ^ i.val) (algebraMap F Q.U.Coefficients a) w
    rw [AlgEquiv.commutes]
  tensorCoordinates := (tensor_splitting Q.base Q.extension Q.σ Q.cyclic (RingEquiv.refl _)
    (fun _ => rfl)).2.choose.trans Q.flatten
  tensorCoordinates_tmul s m := by
    funext ⟨i, w⟩
    exact congrFun ((tensor_splitting Q.base Q.extension Q.σ Q.cyclic (RingEquiv.refl _)
      (fun _ => rfl)).2.choose_spec s m i) w

/-- The cyclic generator on the scalar factor exchanges the two copies. -/
theorem coefficientAction_apply (a : Q.double.Coefficients) (i : Fin 2) (w : Q.U.W) :
    Q.datum.coefficientAction a (i, w) = a (i.rev, w) := by
  obtain ⟨z, rfl⟩ := Q.datum.tensorCoordinates.surjective a
  induction z using TensorProduct.inductionOn with
  | add z t hz ht =>
    simp only [map_add, Pi.add_apply] at *
    rw [hz, ht]
  | tmul s m =>
    rw [Q.datum.tensorCoordinates_tmul, map_mul, Q.datum.coefficientAction_scalar,
      Q.datum.coefficientAction_extend]
    change Q.upperScalar (Q.σ s) (i, w) * m w = Q.upperScalar s (i.rev, w) * m w
    fin_cases i
    · change Q.σ s w * m w = Q.upperScalar s (1, w) * m w
      rw [Q.upperScalar_one]
    · change Q.upperScalar (Q.σ s) (1, w) * m w = s w * m w
      rw [Q.upperScalar_one, Q.σ_involutive s]

end QuadraticUnitaryCoordinates

end Langlands.BaseChange.Unitary
