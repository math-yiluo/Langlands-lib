import Langlands.Representation.Archimedean.SpecialLinearCasimir
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement

/-!
# Harmonic forms on `𝔭` with regular coefficients for `SU(p, q)`

Let `𝔤 = 𝔰𝔩_n(ℂ)`, `p ≤ n`, `q = n - p`, `𝔨 = 𝔰(𝔤𝔩_p × 𝔤𝔩_q)` the block-diagonal trace-zero
matrices (`specialUnitaryCompactLie n p`), and `𝔭 = 𝔭⁺ ⊕ 𝔭⁻` its complement, with `𝔭⁺` the
upper right `p × q` block and `𝔭⁻` the lower left `q × p` block. Both `𝔭⁺` and `𝔭⁻` are
abelian, and the matrix units `E_{ab}`, `a < p ≤ b`, form a basis of `𝔭⁺` whose dual basis of
`𝔭⁻` for the trace form is `E_{ba}`.

For a finite-dimensional representation `σ` of `𝔤` on `F`, the alternating forms on `𝔤`
with values in `F` vanishing on `𝔨` are the elements of `Λ(𝔭)^* ⊗ F`, and carry four operators:
the Koszul differentials `∂` and `∂̄` of the abelian Lie algebras `𝔭⁺` and `𝔭⁻` acting on `F`,

`(∂ f)(x₀, …, x_i) = ∑_j (-1)^j σ(x_j⁺) f(x₀, …, x̂_j, …, x_i)`, `x⁺` the `𝔭⁺`-block of `x`,

and their adjoints `∂^♮`, `∂̄^♮` for an `𝔰𝔲(n)`-invariant inner product on `F`,

`(∂^♮ f)(x₁, …, x_{i-1}) = ∑_{a < p ≤ b} σ(E_{ba}) f(E_{ab}, x₁, …, x_{i-1})`.

This file states that for an irreducible `σ` of regular highest weight the joint kernel of
the four operators is concentrated in degree `p q` (`SpecialUnitaryRegularHarmonicStatement`).
It is a consequence of Kostant's theorem on `𝔲`-cohomology (Knapp–Vogan, *Cohomological
Induction and Unitary Representations*, 1995, Theorem 4.139) applied to the two parabolic
subalgebras `𝔨 ⊕ 𝔭⁺` and `𝔨 ⊕ 𝔭⁻`, together with harmonic theory. The file does not prove
the statement. See `SpecialUnitaryRegularHarmonicStatement.md`.
-/

noncomputable section

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace-zero matrix keeping the entries `X_{ab}` of `X` with `a < p ≤ b` (the upper
right `p × (n - p)` block) and replacing the others by `0`. Its diagonal is zero. -/
def upperBlockMatrix (n p : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) : sl (Fin n) ℂ :=
  ⟨Matrix.of fun a b => if (a : ℕ) < p ∧ p ≤ (b : ℕ) then X a b else 0, by
    show Matrix.trace (n := Fin n) (R := ℂ) _ = 0
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    exact Finset.sum_eq_zero fun (a : Fin n) _ => ite_eq_right_iff.mpr fun h => absurd h (by omega)⟩

/-- The trace-zero matrix keeping the entries `X_{ba}` of `X` with `a < p ≤ b` (the lower
left `(n - p) × p` block) and replacing the others by `0`. Its diagonal is zero. -/
def lowerBlockMatrix (n p : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) : sl (Fin n) ℂ :=
  ⟨Matrix.of fun b a => if (a : ℕ) < p ∧ p ≤ (b : ℕ) then X b a else 0, by
    show Matrix.trace (n := Fin n) (R := ℂ) _ = 0
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    exact Finset.sum_eq_zero fun (a : Fin n) _ => ite_eq_right_iff.mpr fun h => absurd h (by omega)⟩

/-- The projection `x ↦ x⁺` of `𝔰𝔩_n(ℂ)` onto `𝔭⁺`, the upper right `p × (n - p)` block,
along the block-diagonal matrices and the lower left block. -/
def specialUnitaryUpperBlock (n p : ℕ) : sl (Fin n) ℂ →ₗ[ℂ] sl (Fin n) ℂ where
  toFun X := upperBlockMatrix n p X
  map_add' X Y := by
    ext a b
    simp only [upperBlockMatrix, AddMemClass.coe_add, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  map_smul' c X := by
    ext a b
    simp only [upperBlockMatrix, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      RingHom.id_apply]
    split_ifs <;> simp

/-- The projection `x ↦ x⁻` of `𝔰𝔩_n(ℂ)` onto `𝔭⁻`, the lower left `(n - p) × p` block,
along the block-diagonal matrices and the upper right block. -/
def specialUnitaryLowerBlock (n p : ℕ) : sl (Fin n) ℂ →ₗ[ℂ] sl (Fin n) ℂ where
  toFun X := lowerBlockMatrix n p X
  map_add' X Y := by
    ext a b
    simp only [lowerBlockMatrix, AddMemClass.coe_add, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  map_smul' c X := by
    ext a b
    simp only [lowerBlockMatrix, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      RingHom.id_apply]
    split_ifs <;> simp

/-- The matrix unit `E_{ab}` as an element of `𝔰𝔩_n(ℂ)` when `a ≠ b`: the projection
`slProjection` of `E_{ab}` onto the trace-zero matrices, which is `E_{ab}` itself for
`a ≠ b` (and `E_{aa} - 1/n` for `a = b`). -/
def slMatrixUnit (n : ℕ) (a b : Fin n) : sl (Fin n) ℂ :=
  slProjection ℂ (Fin n) (Matrix.single a b 1)

/-- **Harmonic forms on `𝔭` with regular coefficients are concentrated in degree `p q`.**
Let `p ≤ n`, `q = n - p`, and let `σ` be an irreducible finite-dimensional representation of
`𝔰𝔩_n(ℂ)` on `F` of regular highest weight. Let `f` be an alternating `i`-form on
`𝔰𝔩_n(ℂ)` with values in `F` that vanishes when an argument lies in
`𝔨 = specialUnitaryCompactLie n p` (an element of `Λ^i(𝔭)^* ⊗ F`) and lies in the joint
kernel of the four operators
* `(∂ f)(x₀, …, x_i) = ∑_j (-1)^j σ(x_j⁺) f(x₀, …, x̂_j, …, x_i)`,
* `(∂̄ f)(x₀, …, x_i) = ∑_j (-1)^j σ(x_j⁻) f(x₀, …, x̂_j, …, x_i)`,
* `f ↦ ∑_{a < p ≤ b} σ(E_{ba}) f(…, E_{ab}, …)` (`E_{ab}` in a fixed slot `m`),
* `f ↦ ∑_{a < p ≤ b} σ(E_{ab}) f(…, E_{ba}, …)` (`E_{ba}` in a fixed slot `m`),
where `x⁺`, `x⁻` are the upper right and lower left blocks of `x`. The last two conditions,
for every slot and all other arguments, say that the contractions
`∂^♮ f = ∑_{a < p ≤ b} σ(E_{ba}) f(E_{ab}, ·)` and `∂̄^♮ f = ∑_{a < p ≤ b} σ(E_{ab}) f(E_{ba}, ·)`
vanish; for an `𝔰𝔲(n)`-invariant inner product on `F` and the inner product on `Λ(𝔭)^*` with
orthonormal basis the matrix units, `∂^♮` and `∂̄^♮` are multiples of the adjoints of `∂` and
`∂̄` in each degree. If `i ≠ p q`, then `f = 0`. -/
def SpecialUnitaryRegularHarmonicStatement : Prop :=
  ∀ (n p : ℕ), p ≤ n →
  ∀ {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F),
    IsIrreducibleLieRepresentation σ → HasRegularHighestWeight n σ →
  ∀ i : ℕ, i ≠ p * (n - p) →
  ∀ f : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] F,
    (∀ (x : Fin i → sl (Fin n) ℂ) (j : Fin i), x j ∈ specialUnitaryCompactLie n p →
      f x = 0) →
    (∀ x : Fin (i + 1) → sl (Fin n) ℂ,
      ∑ j : Fin (i + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        σ (specialUnitaryUpperBlock n p (x j)) (f (Fin.removeNth j x)) = 0) →
    (∀ x : Fin (i + 1) → sl (Fin n) ℂ,
      ∑ j : Fin (i + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        σ (specialUnitaryLowerBlock n p (x j)) (f (Fin.removeNth j x)) = 0) →
    (∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i),
      ∑ a : Fin n, ∑ b : Fin n, (if (a : ℕ) < p ∧ p ≤ (b : ℕ) then
        σ (slMatrixUnit n b a) (f (Function.update x m (slMatrixUnit n a b))) else 0) = 0) →
    (∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i),
      ∑ a : Fin n, ∑ b : Fin n, (if (a : ℕ) < p ∧ p ≤ (b : ℕ) then
        σ (slMatrixUnit n a b) (f (Function.update x m (slMatrixUnit n b a))) else 0) = 0) →
    f = 0

end Langlands.Archimedean
