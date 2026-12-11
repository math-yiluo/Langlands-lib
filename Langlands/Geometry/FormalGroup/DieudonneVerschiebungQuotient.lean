import Langlands.Geometry.FormalGroup.DieudonneTangentStatement
import Mathlib.Algebra.Module.Torsion.Free

/-! # The Verschiebung comparison for the Dieudonné Frobenius quotient -/

noncomputable section

universe u

open scoped Pointwise

set_option autoImplicit false

namespace Langlands.DieudonneModule

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k

private local instance : RingHomSurjective (σ).toRingHom :=
  ⟨(σ).surjective⟩

private local instance : RingHomSurjective (σ).symm.toRingHom :=
  ⟨(σ).symm.surjective⟩

private local instance : RingHomInvPair (σ).toRingHom (σ).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ

private local instance : RingHomInvPair (σ).symm.toRingHom (σ).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- The prime multiples of the integral Dieudonné module. -/
abbrev primeMultiples (M : DieudonneModule p k) : Submodule W M.X :=
  (p : W) • (⊤ : Submodule W M.X)

/-- Verschiebung followed by reduction modulo the prime. -/
def verschiebungModuloPrime (M : DieudonneModule p k) :
    M.X →ₛₗ[(σ).symm.toRingHom] M.X ⧸ M.primeMultiples :=
  M.primeMultiples.mkQ.comp M.V

private theorem verschiebung_injective (M : DieudonneModule p k) : Function.Injective M.V := by
  intro x y heq
  apply smul_right_injective M.X (WittVector.p_nonzero p k)
  simpa only [M.FV] using congrArg M.F heq

theorem range_frobenius_eq_ker_verschiebungModuloPrime (M : DieudonneModule p k) :
    LinearMap.range M.F = LinearMap.ker M.verschiebungModuloPrime := by
  ext x
  rw [LinearMap.mem_ker]
  change x ∈ LinearMap.range M.F ↔ M.primeMultiples.mkQ (M.V x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, Submodule.mem_top, (M.VF y).symm⟩
  · rintro ⟨y, -, hy⟩
    exact ⟨y, M.verschiebung_injective ((M.VF y).trans hy)⟩

/-- Verschiebung identifies the Frobenius quotient with its image modulo the prime
by an inverse-Frobenius-semilinear equivalence. -/
def frobeniusQuotientEquivVerschiebungImage (M : DieudonneModule p k) :
    M.FrobeniusQuotient ≃ₛₗ[(σ).symm.toRingHom] LinearMap.range M.verschiebungModuloPrime := by
  let f := M.verschiebungModuloPrime.rangeRestrict
  have h : LinearMap.range M.F = LinearMap.ker f := by
    rw [LinearMap.ker_rangeRestrict, range_frobenius_eq_ker_verschiebungModuloPrime]
  refine LinearEquiv.ofBijective ((LinearMap.range M.F).liftQ f h.le)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ f h), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := M.verschiebungModuloPrime.surjective_rangeRestrict y
  exact ⟨(LinearMap.range M.F).mkQ x, hx⟩

@[simp]
theorem frobeniusQuotientEquivVerschiebungImage_mk (M : DieudonneModule p k) (x : M.X) :
    (M.frobeniusQuotientEquivVerschiebungImage ((LinearMap.range M.F).mkQ x)).val =
      M.primeMultiples.mkQ (M.V x) :=
  rfl

end Langlands.DieudonneModule
