import Langlands.AbelianScheme.Tate.WeilPrimeLocalizedIso
import Langlands.RingTheory.PrimeLocalRationalScalar
import Mathlib.Algebra.Module.Lattice

/-! # Reflection of prime-local units on the prime Tate lattice -/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable (p : ℕ) [Fact p.Prime]

private theorem scalar_valuation_nonneg_of_preserves_lattice
    {V : Type u} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [Nontrivial V]
    (Λ : Submodule ℤ_[p] V) [Submodule.IsLattice ℚ_[p] Λ] {c : ℚ_[p]}
    (hc : ∀ x ∈ Λ, c • x ∈ Λ) : 0 ≤ c.valuation := by
  classical
  let b := Module.Free.chooseBasis ℤ_[p] Λ
  let B := b.extendOfIsLattice ℚ_[p]
  let i := B.index_nonempty.some
  let f : Λ →ₗ[ℤ_[p]] ℚ_[p] := (B.coord i).restrictScalars ℤ_[p] ∘ₗ Λ.subtype
  let g : Λ →ₗ[ℤ_[p]] ℚ_[p] := (Algebra.linearMap ℤ_[p] ℚ_[p]).comp (b.coord i)
  have he : f = g := by
    apply b.ext
    intro j
    change B.coord i (b j : V) = algebraMap ℤ_[p] ℚ_[p] (b.coord i (b j))
    have hBj : B j = (b j : V) := Module.Basis.extendOfIsLattice_apply ℚ_[p] b j
    rw [← hBj]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split <;> simp
  have hx : c • B i ∈ Λ := hc _ (by simp [B])
  have hcoord := LinearMap.congr_fun he (⟨c • B i, hx⟩ : Λ)
  change B.coord i (c • B i) = algebraMap ℤ_[p] ℚ_[p] (b.coord i ⟨_, hx⟩) at hcoord
  rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at hcoord
  rw [hcoord, PadicInt.algebraMap_apply]
  exact PadicInt.valuation_coe_nonneg

variable {S : Scheme.{u}} (T : Over S) {A : AbelianScheme S}

local notation "V" => Rational A T p
local notation "Λ" => GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T p

/-- A rational scalar acting as an invertible prime-local endomorphism lifts
to a prime-local unit if the prime Tate image is a nonzero full lattice. -/
def localUnitOfRationalScalar [Nontrivial V] [Submodule.IsLattice ℚ_[p] Λ]
    (q : ℚˣ) (f : HomP p A A) (hf : IsPrimeToPQuasiIsogeny p f)
    (he : homPToHom0 p A A f = (q : ℚ) • Rationalization.identity A) :
    {v : (PrimeLocalIntegers p)ˣ // PrimeLocalIntegers.toRat p v = (q : ℚ)} := by
  have h (x : V) : ((q : ℚ) : ℚ_[p]) • x ∈ Λ ↔ x ∈ Λ := by
    have hmap := rationalHomMap_mem_integralImage_iff p T hf x
    rw [he, map_smul, rationalHomMap_identity, LinearMap.smul_apply, LinearMap.id_apply] at hmap
    exact (algebraMap_smul ℚ_[p] (q : ℚ) x).symm ▸ hmap
  have hq : 0 ≤ ((q : ℚ) : ℚ_[p]).valuation :=
    scalar_valuation_nonneg_of_preserves_lattice p Λ fun x hx => (h x).mpr hx
  have hi : 0 ≤ (((q⁻¹ : ℚˣ) : ℚ) : ℚ_[p]).valuation := by
    apply scalar_valuation_nonneg_of_preserves_lattice p Λ
    intro x hx
    apply (h _).mp
    have hp : ((q : ℚ) : ℚ_[p]) * (((q⁻¹ : ℚˣ) : ℚ) : ℚ_[p]) = 1 := by
      exact_mod_cast q.mul_inv
    simpa only [smul_smul, hp, one_smul] using hx
  exact ⟨PrimeLocalIntegers.unitOfRat p q hq hi, PrimeLocalIntegers.toRat_unitOfRat p q hq hi⟩

end Langlands.AbelianScheme.Tate.PrimeAdic
