import Langlands.Algebra.HarishChandra.SplitCartanVerma
import Langlands.Algebra.HarishChandra.VermaWallCrossing

/-! # The central character of a mirror Verma right ideal

For a split Cartan subalgebra `𝔥` of a finite-dimensional complex Lie algebra `𝔤`, a
real-regular `X ∈ 𝔥` and `λ ∈ 𝔥^*`, every central element `z` of `U(𝔤)` is congruent to a
unique scalar modulo the mirror Verma right ideal `R_X(λ)` (`exists_sub_mem_vermaIdeal`,
`eq_of_sub_mem_vermaIdeal`). This module packages these scalars as an algebra character
`vermaCharacter` of the centre. It also proves that the algebra characters of a ring that
vanish on the kernel of a linear map to a finite-dimensional space are finitely many
(Dedekind's independence of characters). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

open LieModule Langlands.Algebra.UniversalEnveloping

universe v

section Characters

/-- **Finitely many characters on a finite-dimensional quotient.** The algebra characters of
`A` that vanish on the kernel of a linear map `Φ` from `A` to a finite-dimensional space form
a finite set: they factor through `A / ker Φ`, and distinct characters are linearly
independent (`linearIndependent_monoidHom`). -/
theorem finite_algHom_of_ker {A : Type*} [Ring A] [Algebra ℂ A] {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (Φ : A →ₗ[ℂ] W) :
    {χ : A →ₐ[ℂ] ℂ | ∀ a, Φ a = 0 → χ a = 0}.Finite := by
  classical
  set C := {χ : A →ₐ[ℂ] ℂ | ∀ a, Φ a = 0 → χ a = 0}
  have hfd : FiniteDimensional ℂ (A ⧸ LinearMap.ker Φ) :=
    LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange Φ).symm
  let g : C → Module.Dual ℂ (A ⧸ LinearMap.ker Φ) := fun χ =>
    (LinearMap.ker Φ).liftQ χ.1.toLinearMap fun a ha => χ.2 a ha
  let e : Module.Dual ℂ (A ⧸ LinearMap.ker Φ) →ₗ[ℂ] (A → ℂ) :=
    { toFun := fun f a => f (Submodule.Quotient.mk a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective fun χ : C => (χ.1 : A →* ℂ) := by
    intro χ₁ χ₂ h
    refine Subtype.ext (AlgHom.ext fun a => ?_)
    exact congrArg (fun f : A →* ℂ => f a) h
  have hcomp : (e ∘ g) = (fun f : A →* ℂ => (f : A → ℂ)) ∘ fun χ : C => (χ.1 : A →* ℂ) := by
    funext χ a
    rfl
  have hli : LinearIndependent ℂ g := by
    refine LinearIndependent.of_comp e ?_
    rw [hcomp]
    exact (linearIndependent_monoidHom A ℂ).comp _ hinj
  have : Finite C := hli.finite_of_isNoetherian
  exact Set.toFinite C

end Characters

section VermaCharacter

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (hC : IsSplitCartan H) {X : H} (hX : IsRealRegular H X)
  (lam : H →ₗ[ℂ] ℂ)

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The scalar congruent to a central element modulo `R_X(λ)`. -/
def vermaScalar (z : Subalgebra.center ℂ U) : ℂ :=
  Classical.choose (exists_sub_mem_vermaIdeal hC hX (z : U)
    (fun _ => commutatorMap_eq_zero_of_mem_center z.2 _) lam)

theorem sub_vermaScalar_mem (z : Subalgebra.center ℂ U) :
    (z : U) - algebraMap ℂ U (vermaScalar hC hX lam z) ∈ vermaIdeal H X lam :=
  Classical.choose_spec (exists_sub_mem_vermaIdeal hC hX (z : U)
    (fun _ => commutatorMap_eq_zero_of_mem_center z.2 _) lam)

theorem vermaScalar_eq {z : Subalgebra.center ℂ U} {s : ℂ}
    (hs : (z : U) - algebraMap ℂ U s ∈ vermaIdeal H X lam) : vermaScalar hC hX lam z = s :=
  eq_of_sub_mem_vermaIdeal hC hX lam (z : U) (sub_vermaScalar_mem hC hX lam z) hs

/-- **The central character of `R_X(λ)`**: the algebra character of the centre of `U(𝔤)`
sending `z` to the scalar `s` with `z - s ∈ R_X(λ)`. -/
def vermaCharacter : Subalgebra.center ℂ U →ₐ[ℂ] ℂ where
  toFun := vermaScalar hC hX lam
  map_one' := by
    refine vermaScalar_eq hC hX lam ?_
    rw [OneMemClass.coe_one, map_one, sub_self]
    exact zero_mem _
  map_mul' z₁ z₂ := by
    refine vermaScalar_eq hC hX lam ?_
    set s₁ := vermaScalar hC hX lam z₁
    set s₂ := vermaScalar hC hX lam z₂
    have h : ((z₁ * z₂ : Subalgebra.center ℂ U) : U) - algebraMap ℂ U (s₁ * s₂) =
        ((z₁ : U) - algebraMap ℂ U s₁) * (z₂ : U) +
          s₁ • ((z₂ : U) - algebraMap ℂ U s₂) := by
      rw [MulMemClass.coe_mul, map_mul, smul_sub, Algebra.smul_def, Algebra.smul_def, sub_mul]
      abel
    rw [h]
    exact add_mem (vermaIdeal_mul_mem X lam (sub_vermaScalar_mem hC hX lam z₁) _)
      (Submodule.smul_mem _ _ (sub_vermaScalar_mem hC hX lam z₂))
  map_zero' := by
    refine vermaScalar_eq hC hX lam ?_
    rw [ZeroMemClass.coe_zero, map_zero, sub_self]
    exact zero_mem _
  map_add' z₁ z₂ := by
    refine vermaScalar_eq hC hX lam ?_
    have h : ((z₁ + z₂ : Subalgebra.center ℂ U) : U) -
        algebraMap ℂ U (vermaScalar hC hX lam z₁ + vermaScalar hC hX lam z₂) =
        ((z₁ : U) - algebraMap ℂ U (vermaScalar hC hX lam z₁)) +
          ((z₂ : U) - algebraMap ℂ U (vermaScalar hC hX lam z₂)) := by
      rw [AddMemClass.coe_add, map_add]
      abel
    rw [h]
    exact add_mem (sub_vermaScalar_mem hC hX lam z₁) (sub_vermaScalar_mem hC hX lam z₂)
  commutes' c := by
    refine vermaScalar_eq hC hX lam ?_
    rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact zero_mem _

theorem sub_vermaCharacter_mem (z : Subalgebra.center ℂ U) :
    (z : U) - algebraMap ℂ U (vermaCharacter hC hX lam z) ∈ vermaIdeal H X lam :=
  sub_vermaScalar_mem hC hX lam z

theorem vermaCharacter_eq {z : Subalgebra.center ℂ U} {s : ℂ}
    (hs : (z : U) - algebraMap ℂ U s ∈ vermaIdeal H X lam) : vermaCharacter hC hX lam z = s :=
  vermaScalar_eq hC hX lam hs

end VermaCharacter

end Langlands.Algebra.HarishChandra
