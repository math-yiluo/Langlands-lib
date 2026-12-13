import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization
import Langlands.BaseChange.Unitary.SimilitudeTangentComparison
import Langlands.BaseChange.Unitary.SimilitudeLieTracePairing

/-! # The trace pairing on the actual similitude tangent space -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.BaseChange
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution.TangentPointModel

universe u

variable {k F S A : Type u} [Field k] [Field F] [Algebra k F] [Field S]
  [Algebra k S] [Algebra F S] [IsScalarTower k F S] [Ring A] [Algebra k A]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {σ : AlgebraInvolution k A} (m : TangentPointModel G σ F S)
  (hS : Function.Injective (algebraMap S (S ⊗[k] A)))

private local instance : CommGroup (lieKernel G F) := lieKernelCommGroup G
private local instance : Module F (Additive (lieKernel G F)) := lieKernelModule G

local notation "W" => Additive (lieKernel G F)
local notation "τ" => σ.baseChange S
local notation "e" => m.linearEquiv hS

/-- The coordinate trace form pulled back to the dual-number identity kernel. -/
def tracePairing : LinearMap.BilinForm F W :=
  (similitudeLieTracePairing F τ).comp (e).toLinearMap (e).toLinearMap

theorem tracePairing_nondegenerate [CharZero F] [FiniteDimensional F (S ⊗[k] A)]
    [Nontrivial (S ⊗[k] A)] [IsSemisimpleRing (S ⊗[k] A)] :
    (m.tracePairing hS).Nondegenerate := by
  have h := similitudeLieTracePairing_nondegenerate F τ
  constructor
  · intro x hx
    apply (e).injective
    rw [show (e) (0 : W) = 0 from (e).toLinearMap.map_zero]
    exact h.1 _ (fun y => by
      simpa only [tracePairing, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe,
        (e).apply_symm_apply] using hx ((e).symm y))
  · intro y hy
    apply (e).injective
    rw [show (e) (0 : W) = 0 from (e).toLinearMap.map_zero]
    exact h.2 _ (fun x => by
      simpa only [tracePairing, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe,
        (e).apply_symm_apply] using hy ((e).symm x))

theorem tracePairing_adjoint (g : Lie.AffinePoints G F) (x y : W) :
    m.tracePairing hS (adjoint G F g x) (adjoint G F g y) = m.tracePairing hS x y := by
  let g' := m.base g
  let α := unitConjugationAlgEquiv (F := F) g'.val.1
  have hα (z : S ⊗[k] A) : τ (α z) = α (τ z) := (τ).apply_conj_of_mem_similitudes g' z
  exact similitudeLieTracePairing_isometry F τ α hα (e x) (e y) _ _
    (m.linearEquiv_adjoint hS g x) (m.linearEquiv_adjoint hS g y)

private def coefficientAut (γ : S ≃ₐ[F] S) : S ⊗[k] A ≃ₐ[F] S ⊗[k] A where
  __ := (Algebra.TensorProduct.congr (γ.restrictScalars k) (AlgEquiv.refl : A ≃ₐ[k] A)).toRingEquiv
  commutes' c := by
    rw [Algebra.TensorProduct.algebraMap_apply]
    change γ (algebraMap F S c) ⊗ₜ[k] (1 : A) = algebraMap F S c ⊗ₜ[k] 1
    rw [γ.commutes]

/-- An endomorphism acting by a coefficient automorphism in the dual-number
coordinates preserves the trace form on tangent points. -/
theorem tracePairing_coefficient (γ : S ≃ₐ[F] S) (x y x' y' : W)
    (hx : m.dual x'.toMul.val = σ.pointsMap
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k)
        (γ.restrictScalars k).toAlgHom) (m.dual x.toMul.val))
    (hy : m.dual y'.toMul.val = σ.pointsMap
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k)
        (γ.restrictScalars k).toAlgHom) (m.dual y.toMul.val)) :
    m.tracePairing hS x' y' = m.tracePairing hS x y := by
  let α := coefficientAut (k := k) (A := A) γ
  let f := (γ.restrictScalars k).toAlgHom
  have hα (z : S ⊗[k] A) : τ (α z) = α (τ z) :=
    (σ.changeCoefficients_involution f z).symm
  exact similitudeLieTracePairing_isometry F τ α hα (e x) (e y) (e x') (e y')
    (m.linearEquiv_coefficient hS f x x' hx) (m.linearEquiv_coefficient hS f y y' hy)

end Langlands.Shimura.AlgebraInvolution.TangentPointModel
