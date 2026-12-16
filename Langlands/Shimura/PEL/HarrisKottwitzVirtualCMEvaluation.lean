import Langlands.Shimura.PEL.HarrisKottwitzVirtualQuadraticEvaluation
import Langlands.Geometry.FormalGroup.DieudonneIsocrystal

/-! # Restriction of a CM isocrystal frame to the integral lattice -/

noncomputable section
open NumberField
open scoped Classical NumberField
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace WittQuadratic
open CrystalPeriod
variable
    {L : Type} [Field L] [NumberField L] [Algebra.IsQuadraticExtension ℚ L]
    {τ₀ : L →+* ℂ}
    {M : Type} [Field M] [CharZero M]
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {θ : ℂ →+* PadicAlgCl p} {C : WittClosure p k}
    (Q : WittQuadratic C θ τ₀) (N : DieudonneModule p k) (f : End (WittVector p k) N.X)
local notation "W" => WittVector p k

local notation "F" => FractionRing (WittVector p k)
local notation "σ'" => WittVector.FractionRing.frobenius p k
local notation "S" => (N).RationalSpace
variable [Algebra L M] {J : Type} [Field J] [CharZero J]
    [Algebra J (FractionRing (WittVector p k))] (alg : Algebra ℚ M)
    (ξ : (J ⊗[ℚ] M) →ₗ[J] Module.Dual (FractionRing (WittVector p k))
      N.RationalSpace)
    (ht : ∀ z y, ξ (z * (1 ⊗ₜ[ℚ] algebraMap L M Q.x)) y =
      ξ z (f.baseChange (FractionRing (WittVector p k)) y))
    (hs : ∀ y, (∀ m, ξ (1 ⊗ₜ[ℚ] m) y = 0) → y = 0)
local notation "j" => TensorProduct.mk W F (N).X 1

/-- Evaluate the field frame on the integral Dieudonné module. -/
def cmEvaluation : QuadraticEvaluation alg Q (algebraMap J F) (f) where
  form := {
    toFun := fun z => ((ξ z).restrictScalars W).comp (j)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }
  left := by
    intro a m y
    change ξ (a ⊗ₜ[ℚ] m) (j y) = _ * ξ (1 ⊗ₜ[ℚ] m) (j y)
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
      LinearMap.smul_apply, Algebra.smul_def, smul_eq_mul, mul_one]
  generator := by
    intro m y
    change ξ (1 ⊗ₜ[ℚ] ((Q.x : L) • m)) (j y) = ξ (1 ⊗ₜ[ℚ] m) (j ((f) y))
    have ht_tensor (x y : M) : ((1 : J) ⊗ₜ[ℚ] x) * (1 ⊗ₜ[ℚ] y) = 1 ⊗ₜ[ℚ] (x * y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [Algebra.smul_def, mul_comm _ m, ← ht_tensor, ht]
    exact congrArg (ξ (1 ⊗ₜ[ℚ] m)) (LinearMap.baseChange_tmul f _ _)
  separates := by
    intro y hy
    apply Module.Flat.tensorProduct_mk_injective W (N).X F
    rw [map_zero]
    exact hs _ hy

omit [NumberField L] [Algebra.IsQuadraticExtension ℚ L] [CharZero M] in
theorem cmEvaluation_frobenius (z : J ⊗[ℚ] M)
    (hf : ∀ m (x : S), ξ (z * (1 ⊗ₜ[ℚ] m)) ((N).rationalFrobenius x) =
      σ' (ξ (1 ⊗ₜ[ℚ] m) x)) (m : M) (y : (N).X) :
    (Q.cmEvaluation N f alg ξ ht hs).form (z * (1 ⊗ₜ[ℚ] m)) ((N).F y) =
      σ' ((Q.cmEvaluation N f alg ξ ht hs).form (1 ⊗ₜ[ℚ] m) y) := by
  have h := hf m (1 ⊗ₜ[W] y)
  rw [DieudonneModule.rationalFrobenius_tmul, map_one] at h
  exact h

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
