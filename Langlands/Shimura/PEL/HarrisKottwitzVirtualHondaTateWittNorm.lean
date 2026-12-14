import Langlands.Geometry.FormalGroup.DieudonneRationalRealization
import Langlands.Shimura.Unitary.KottwitzLocalTestDatum

/-! # Descent of a commuting action by a cyclic norm correction -/

set_option autoImplicit false
open scoped Padic TensorProduct
open Langlands.DieudonneModule
namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal

local notation "W" p:max k:max => WittVector p k
local notation "QW" p:max k:max => FractionRing (WittVector p k)

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- Remove a cyclic norm accounting for the difference between the lattice
and its image under the prescribed power of Frobenius. -/
def VirtualWittNormStatement {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (k : Type) [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
    {V : Type} [AddCommGroup V] [Module (W p k) V] [Module (QW p k) V]
    [IsScalarTower (W p k) (QW p k) V] [FiniteDimensional (QW p k) V]
    {C : Type} [Ring C] [Algebra ℚ_[p] C] {M : Type} [Field M] [Algebra ℚ M]
    (D : AddMonoid.End V) (L : Submodule (W p k) V) (g : M) : Prop :=
  letI : Algebra ℚ_[p] (QW p k) := (padicToWittFraction p k).toAlgebra
  letI : CharZero (QW p k) := Algebra.charZero_of_charZero ℚ_[p] (QW p k)
  letI := Algebra.restrictScalars ℚ_[p] (QW p k) (Module.End (QW p k) V)
  letI := Module.compHom V (padicToWittFraction p k)
  let τ := U.frobenius.restrictScalars ℚ
  ∀ (F : C →ₐ[ℚ_[p]] Module.End (QW p k) V)
    (A : QW p k ⊗[ℚ] M →ₐ[QW p k] Module.End (QW p k) V),
  Function.Injective D → L.FG → Submodule.span (QW p k) (L : Set V) = ⊤ →
  D^[r] '' (L : Set V) = A (1 ⊗ₜ[ℚ] g) '' (L : Set V) →
  (∀ a x, D (a • x) = WittVector.FractionRing.frobenius p k a • D x) →
  (∀ m x, D (A (1 ⊗ₜ[ℚ] m) x) = A (1 ⊗ₜ[ℚ] m) (D x)) →
  Function.Injective F → (∀ c x, D (F c x) = F c (D x)) →
  (∀ c m, Commute (F c) (A (1 ⊗ₜ[ℚ] m))) → g ≠ 0 →
  (∃ b : U.field.Carrier ⊗[ℚ] M, ((List.range r).map fun i =>
    AlgebraInvolution.changeCoefficients (τ ^ i).toAlgHom b).prod = (1 : U.field.Carrier) ⊗ₜ[ℚ] g) →
  ∃ S : Submodule ℚ_[p] V, FiniteDimensional ℚ_[p] S ∧
    Module.finrank ℚ_[p] S = Module.finrank (QW p k) V ∧
      ∃ G : C →ₐ[ℚ_[p]] Module.End ℚ_[p] S, Function.Injective G ∧ ∀ c x, (G c x).val = F c x.val

end Langlands.Shimura.PEL.KottwitzPointCount
