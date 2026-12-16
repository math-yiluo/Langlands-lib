import Langlands.Shimura.PEL.HarrisKottwitzVirtualPadicNorm
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Rational determinants for a lattice stable under a quadratic generator -/

noncomputable section
open Module
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.Shimura.PEL.KottwitzPointCount

namespace CrystalPeriod

variable {L V I : Type*} [Field L] [CharZero L] [Algebra.IsQuadraticExtension ℚ L]
    [AddCommGroup V] [Module ℚ V] [Module L V] [IsScalarTower ℚ L V]
    (b : Basis I L V) (x : L) (hx : ∀ q : ℚ, algebraMap ℚ L q ≠ x)

private def doubleIndex (I : Type*) : I ⊕ I ≃ Fin 2 × I where
  toFun := Sum.elim (fun i => (1, i)) (fun i => (0, i))
  invFun := fun j => if j.1 = 0 then Sum.inr j.2 else Sum.inl j.2
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨j, i⟩; fin_cases j <;> rfl

/-- Restriction of scalars in two blocks, with the original vectors first. -/
def quadraticBasis : Basis (I ⊕ I) ℚ V := by
  have hi : LinearIndependent ℚ ![x, (1 : L)] := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero, fun q => ?_⟩
    change q • (1 : L) ≠ x
    rw [Algebra.smul_def, mul_one]
    exact hx q
  let e := basisOfLinearIndependentOfCardEqFinrank hi (by
    rw [Fintype.card_fin, Algebra.IsQuadraticExtension.finrank_eq_two])
  exact (e.smulTower b).reindex (doubleIndex I).symm

theorem quadraticBasis_apply (i : I ⊕ I) :
    quadraticBasis b x hx i = Sum.elim b (fun j => x • b j) i := by
  cases i <;> simp [quadraticBasis, doubleIndex, coe_basisOfLinearIndependentOfCardEqFinrank]

end CrystalPeriod

/-- Parity of the determinant of the two blocks in the rationalized integral basis.
The irreducibility hypothesis on the monic quadratic is written as absence of a root. -/
def QuadraticLatticeOrderStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L V Λ I : Type*} [Field L] [CharZero L]
    [Algebra.IsQuadraticExtension ℚ L] [AddCommGroup V] [Module ℚ V] [Module L V]
    [IsScalarTower ℚ L V] [AddCommGroup Λ] [Fintype I] [DecidableEq I]
    (x : L) (t d : ℤ), x ^ 2 - t * x + d = 0 →
    (∀ a : ZMod p, a ^ 2 - t * a + d ≠ 0) →
    ∀ (e : V ≃ₗ[ℚ] ℚ ⊗[ℤ] Λ),
    (∀ y : Λ, ∃ z : Λ, e (x • e.symm ((1 : ℚ) ⊗ₜ[ℤ] y)) = (1 : ℚ) ⊗ₜ[ℤ] z) →
    ∀ (b : Basis I L V) (w : Basis (I ⊕ I) ℤ Λ),
      let D := ((w.baseChange ℚ).toMatrix (e ∘ Sum.elim b (fun i => x • b i))).det
      ∃ h : D ≠ 0, Even (rationalOrder p (Units.mk0 D h))

end Langlands.Shimura.PEL.KottwitzPointCount
