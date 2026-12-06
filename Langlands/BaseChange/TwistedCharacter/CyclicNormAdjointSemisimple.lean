import Langlands.BaseChange.TwistedCharacter.AdjointFixedSpace
import Langlands.BaseChange.TwistedCharacter.SemilinearDegeneration
import Langlands.BaseChange.TwistedCharacter.SemisimpleAdjoint
import Langlands.BaseChange.TwistedCharacter.SemisimpleSlice
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Semisimplicity of the twisted adjoint at a semisimple cyclic norm -/

noncomputable section

namespace Langlands.BaseChange

open JacquetLanglands Matrix Module _root_.Polynomial

private theorem isSemisimple_restrictCoefficientEnd {F E V : Type*}
    [NontriviallyNormedField F] [PerfectField F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [FiniteDimensional F V] [FiniteDimensional E V]
    {T : End E V} (hT : T.IsSemisimple) :
    (restrictCoefficientEnd (F := F) T).IsSemisimple := by
  let r : End E V →ₐ[F] End F V := restrictCoefficientEnd
  have hr : Function.Injective r := by
    intro x y h
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun h v
  have hrad : IsRadical (minpoly F (r T)) := by
    intro k p hp
    rw [minpoly.dvd_iff, map_pow] at hp
    rw [minpoly.dvd_iff]
    let S := aeval T (p.map (algebraMap F E))
    have heval : aeval (r T) p = r S := by
      change aeval (r T) p = r (aeval T (p.map (algebraMap F E)))
      rw [aeval_algHom_apply, aeval_map_algebraMap]
    rw [heval] at hp ⊢
    have hnil : IsNilpotent S := ⟨k, hr (by simpa only [map_pow, map_zero] using hp)⟩
    rw [Module.End.eq_zero_of_isNilpotent_isSemisimple hnil (hT.aeval _), map_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (hrad.squarefree (minpoly.ne_zero_of_finite F _)) (minpoly.aeval F _)

/-- Semisimplicity of the cyclic norm's action on column vectors over the coefficient field. -/
def HasSemisimpleCyclicNorm {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (σ : E ≃ₐ[F] E) (l : ℕ) (δ : GeneralLinear n E) : Prop :=
  Module.End.IsSemisimple (cyclicNorm σ l δ).val.toLin'

/-- Over a characteristic-zero base, a semisimple cyclic norm has semisimple twisted adjoint. -/
theorem isSemisimple_twistedAdjoint_of_cyclicNorm {F E : Type*}
    [NontriviallyNormedField F] [CharZero F] [Field E] [Algebra F E]
    {n l : ℕ} {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ l) (δ : GeneralLinear n E)
    (hN : HasSemisimpleCyclicNorm σ l δ) :
    Module.End.IsSemisimple (twistedAdjointAlgEquiv σ δ).toLinearMap := by
  let : FiniteDimensional F E := hσ.1
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let Mat := Matrix (Fin n) (Fin n) E
  let N := cyclicNorm σ l δ
  let e : Mat ≃ₐ[E] End E (Fin n → E) := Matrix.toLinAlgEquiv'
  let u := Units.map e.toMonoidHom N
  let S := ((N.mulLeftLinearEquiv E Mat).trans (N⁻¹.mulRightLinearEquiv E)).toLinearMap
  let T := ((u.mulLeftLinearEquiv E _).trans (u⁻¹.mulRightLinearEquiv E)).toLinearMap
  have hconj : e.toLinearEquiv.toLinearMap ∘ₗ S = T ∘ₗ e.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro X
    change e (N.val * X * (N⁻¹ : GeneralLinear n E).val) =
      u.val * e X * (u⁻¹ : (End E (Fin n → E))ˣ).val
    rw [map_mul, map_mul, ← map_inv]
    rfl
  have hS : Module.End.IsSemisimple S :=
    (LinearEquiv.isSemisimple_iff S T e.toLinearEquiv hconj).mpr
      (isSemisimple_conjugationOnEnd u hN)
  let a := twistedMatrixConj σ δ
  change Module.End.IsSemisimple a.toLinearMap
  apply isSemisimple_of_isUnit_of_pow ((Module.End.isUnit_iff _).mpr a.bijective) hσ.pos
  let r : (Mat ≃ₗ[F] Mat) →* End F Mat := LinearEquiv.automorphismGroup.toLinearMapMonoidHom
  have hpow : r a ^ l = r (twistedMatrixConj (1 : E ≃ₐ[F] E) N) := by
    rw [← map_pow]
    rw [show a ^ l = twistedMatrixConj (1 : E ≃ₐ[F] E) N by
      rw [show a = twistedMatrixConj σ δ by rfl, twistedMatrixConj_pow, hσ.pow_eq_one]]
  change (r a ^ l).IsSemisimple
  rw [hpow]
  convert isSemisimple_restrictCoefficientEnd (F := F) hS using 1
  apply LinearMap.ext
  intro X
  change twistedMatrixConj (1 : E ≃ₐ[F] E) N X = N.val * X * (N⁻¹ : GeneralLinear n E).val
  rw [twistedMatrixConj_apply]
  rfl

end Langlands.BaseChange
