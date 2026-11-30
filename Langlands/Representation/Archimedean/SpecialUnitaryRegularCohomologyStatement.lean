import Mathlib.Algebra.Lie.Classical
import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.Archimedean.RelativeLieCohomology
import Langlands.Representation.Unitary.Basic
import Langlands.Shimura.Unitary.Signature

/-!
# Cohomology of unitary `(𝔤, K)`-modules of `SU(p, q)` with regular coefficients

For `p ≤ n` and `q = n - p`, the group `SU(p, q)` of matrices of determinant one
preserving the Hermitian form `J = diag(1, …, 1, -1, …, -1)` (`p` entries `1`, the Library's
`Langlands.Shimura.signatureMatrix n p`) has maximal compact subgroup
`K = S(U(p) × U(q))`, the special unitary matrices commuting with `J`, and complexified Lie
algebra `𝔤 = 𝔰𝔩_n(ℂ)`, in which the real Lie algebra is
`𝔰𝔲(p, q) = {X | X* J + J X = 0, tr X = 0}` and the complexified Lie algebra of `K` is
`𝔨 = {X ∈ 𝔰𝔩_n(ℂ) | X J = J X}`. This file defines `K` and `𝔨`, `(𝔤, K)`-modules,
unitarizability, and regular highest weight of a finite-dimensional representation of
`𝔰𝔩_n(ℂ)`, and states the theorem of Vogan and Zuckerman (1984), Theorems 5.5 and 5.6, for
regular coefficients: the relative cohomology `H^i(𝔤, 𝔨; X ⊗ F)` of an irreducible
unitarizable `(𝔤, K)`-module `X` and an irreducible finite-dimensional representation `F` of
regular highest weight vanishes for `i ≠ pq`. See
`SpecialUnitaryRegularCohomologyStatement.md`.
-/

noncomputable section

open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.SpecialLinear (sl)

/-! ## The maximal compact subgroup and its complexified Lie algebra -/

/-- `K = S(U(p) × U(n - p))`: the special unitary matrices commuting with the signature
matrix `J = diag(1, …, 1, -1, …, -1)` with `p` entries `1`. It is the maximal compact
subgroup `SU(p, n - p) ∩ U(n)` of `SU(p, n - p)`, since a unitary `g` satisfies
`g* J g = J` exactly when `g J = J g`. -/
def specialUnitaryCompact (n p : ℕ) : Subgroup (Matrix.specialUnitaryGroup (Fin n) ℂ) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) ℂ) * Langlands.Shimura.signatureMatrix n p =
    Langlands.Shimura.signatureMatrix n p * (g : Matrix (Fin n) (Fin n) ℂ)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Submonoid.coe_mul] at ha hb ⊢
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]
    have h := congrArg star ha
    simp only [star_mul, Langlands.Shimura.signatureMatrix_star] at h
    exact h.symm

/-- The complexified Lie algebra `𝔨 = 𝔰(𝔤𝔩_p(ℂ) × 𝔤𝔩_{n-p}(ℂ))` of `S(U(p) × U(n - p))`: the
trace-zero matrices commuting with the signature matrix `J`. -/
def specialUnitaryCompactLie (n p : ℕ) : LieSubalgebra ℂ (sl (Fin n) ℂ) where
  carrier := {X | (X : Matrix (Fin n) (Fin n) ℂ) * Langlands.Shimura.signatureMatrix n p =
    Langlands.Shimura.signatureMatrix n p * (X : Matrix (Fin n) (Fin n) ℂ)}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    change ((X : Matrix (Fin n) (Fin n) ℂ) + Y) * _ = _ * ((X : Matrix (Fin n) (Fin n) ℂ) + Y)
    rw [add_mul, mul_add, hX, hY]
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change (c • (X : Matrix (Fin n) (Fin n) ℂ)) * _ = _ * (c • (X : Matrix (Fin n) (Fin n) ℂ))
    rw [Matrix.smul_mul, Matrix.mul_smul, hX]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [LieAlgebra.SpecialLinear.sl_bracket, sub_mul, mul_sub, mul_assoc, hY, ← mul_assoc, hX,
      mul_assoc (Y : Matrix (Fin n) (Fin n) ℂ), hX, ← mul_assoc, hY, mul_assoc, mul_assoc]

/-! ## `(𝔤, K)`-modules, unitarizability and regular coefficients -/

universe uV uF

section Modules

variable (n p : ℕ) {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- `(ρ, π)` is a `(𝔰𝔩_n(ℂ), S(U(p) × U(n - p)))`-module, a `(𝔤, K)`-module of
`SU(p, n - p)` with the complexified Lie algebra `𝔰𝔲(p, n - p) ⊗ ℂ = 𝔰𝔩_n(ℂ)`, in the
locally `K`-finite form of `IsComplexGKModule`: every vector is `K`-finite (its orbit spans
a finite-dimensional subspace); for every vector `v` and every linear functional `ℓ`,
`k ↦ ℓ(ρ(k) v)` is continuous; along every curve `γ` in `K` with `γ(0) = 1` whose entries
are differentiable at `0` with derivative matrix `X ∈ 𝔰𝔩_n(ℂ)`, the function
`t ↦ ℓ(ρ(γ(t)) v)` has derivative `ℓ(π(X) v)` at `0`; and `ρ(k) π(X) = π(k X k*) ρ(k)` for
`k ∈ K`. These are the conditions of Getz–Hahn 2024, Definition 4.4.6, except that
Getz–Hahn also ask `V` to be a countable direct sum of finite-dimensional `K`-invariant
subspaces; countability is not imposed here. An irreducible module, as in
`SpecialUnitaryRegularVanishingStatement`, is countable-dimensional anyway: the enveloping
algebra, of countable dimension, applied to the finite-dimensional span of the orbit of a
nonzero vector exhausts it by finite-dimensional `K`-stable subspaces. -/
def IsSpecialUnitaryGKModule (ρ : Representation ℂ (specialUnitaryCompact n p) V)
    (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  (∀ v : V, FiniteVectors.IsFiniteVector ρ v) ∧
  (∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k : specialUnitaryCompact n p => ℓ (ρ k v)) ∧
  (∀ (γ : ℝ → specialUnitaryCompact n p) (X : sl (Fin n) ℂ), γ 0 = 1 →
    (∀ i j, HasDerivAt
      (fun t => (((γ t : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) i j)) ((X : Matrix (Fin n) (Fin n) ℂ) i j) 0) →
      ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π X v)) 0) ∧
  ∀ (k : specialUnitaryCompact n p) (X Y : sl (Fin n) ℂ),
    (Y : Matrix (Fin n) (Fin n) ℂ) =
      ((k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (X : Matrix (Fin n) (Fin n) ℂ) *
        star ((k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) →
      ∀ v : V, ρ k (π X v) = π Y (ρ k v)

/-- A `(𝔰𝔩_n(ℂ), S(U(p) × U(n - p)))`-module `(ρ, π)` is unitarizable (infinitesimally unitary,
Knapp–Vogan 1995, (0.5)) when it admits a positive definite Hermitian form `⟨·, ·⟩` invariant
under `ρ(k)` for every `k ∈ K` and skew under the real Lie algebra `𝔰𝔲(p, n - p)`: for every
`X ∈ 𝔰𝔩_n(ℂ)` with `X* J + J X = 0`, `⟨π(X) v, w⟩ + ⟨v, π(X) w⟩ = 0`. -/
def IsSpecialUnitaryUnitarizable (ρ : Representation ℂ (specialUnitaryCompact n p) V)
    (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ b : Langlands.InvariantPositiveForm ρ, ∀ X : sl (Fin n) ℂ,
    (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * Langlands.Shimura.signatureMatrix n p +
        Langlands.Shimura.signatureMatrix n p * (X : Matrix (Fin n) (Fin n) ℂ) = 0 →
      ∀ v w : V, b.inner (π X v) w + b.inner v (π X w) = 0

end Modules

section Coefficients

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {F : Type uF} [AddCommGroup F] [Module ℂ F]

/-- A representation `σ` of a complex Lie algebra is irreducible: `F` is nonzero and has no
subspace other than `0` and `F` stable under every `σ(X)`. -/
def IsIrreducibleLieRepresentation (σ : L →ₗ⁅ℂ⁆ Module.End ℂ F) : Prop :=
  Nontrivial F ∧ ∀ W : Submodule ℂ F, (∀ (X : L), ∀ w ∈ W, σ X w ∈ W) → W = ⊥ ∨ W = ⊤

variable (n : ℕ)

/-- The representation `σ` of `𝔰𝔩_n(ℂ)` has a vector of regular highest weight: a nonzero `v`
killed by the strictly upper triangular matrices, on which a diagonal matrix
`X = diag(x₀, …, x_{n-1})` of trace zero acts by `∑_k μ_k x_k` for a strictly decreasing
`μ : Fin n → ℤ`. For an irreducible finite-dimensional `σ`, `v` is a highest weight vector
for the upper triangular Borel subalgebra, and the condition says that the highest weight is
regular (`λ(H_α) > 0` for every positive coroot `H_α = E_{kk} - E_{ll}`, `k < l`; the weight
determines `μ` up to an additive constant). -/
def HasRegularHighestWeight (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) : Prop :=
  ∃ v : F, v ≠ 0 ∧ ∃ μ : Fin n → ℤ, StrictAnti μ ∧
    (∀ X : sl (Fin n) ℂ, (∀ i j : Fin n, j ≤ i → (X : Matrix (Fin n) (Fin n) ℂ) i j = 0) →
      σ X v = 0) ∧
    ∀ X : sl (Fin n) ℂ, (∀ i j : Fin n, i ≠ j → (X : Matrix (Fin n) (Fin n) ℂ) i j = 0) →
      σ X v = (∑ k : Fin n, (μ k : ℂ) * (X : Matrix (Fin n) (Fin n) ℂ) k k) • v

end Coefficients

/-! ## The theorem of Vogan and Zuckerman for regular coefficients -/

/-- **Vogan–Zuckerman (1984), Theorems 5.5 and 5.6, for regular coefficients**, on
`SU(p, n - p)`, `p ≤ n`: let `(ρ, π)` be an irreducible admissible unitarizable
`(𝔰𝔩_n(ℂ), S(U(p) × U(n - p)))`-module and `σ` an irreducible finite-dimensional
representation of `𝔰𝔩_n(ℂ)` of regular highest weight. Then the relative Lie algebra
cohomology `H^i(𝔤, 𝔨; V ⊗ F)` vanishes in every degree `i ≠ p (n - p)`.

By Theorem 5.6 a nonzero `H^*` forces `V ≅ A_𝔮(λ)` for a `θ`-stable parabolic `𝔮 = 𝔩 + 𝔲` with
`F / 𝔲 F` one-dimensional; regularity forces `𝔩` to be a Cartan subalgebra, contained in
`𝔨` since `SU(p, n - p)` has a compact Cartan subgroup, and Theorem 5.5 then concentrates the
cohomology in degree `R = dim(𝔲 ∩ 𝔭) = p (n - p)`. -/
def SpecialUnitaryRegularVanishingStatement : Prop :=
  ∀ (n p : ℕ), p ≤ n →
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (specialUnitaryCompact n p) V)
    (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V),
    IsSpecialUnitaryGKModule n p ρ π → IsIrreducibleGKModule ρ π →
    IsAdmissibleGKModule ρ → IsSpecialUnitaryUnitarizable n p ρ π →
  ∀ {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F),
    IsIrreducibleLieRepresentation σ → HasRegularHighestWeight n σ →
  ∀ i : ℕ, i ≠ p * (n - p) →
    Subsingleton (relativeLieAlgebraCohomology (lieTensorRepresentation π σ)
      (specialUnitaryCompactLie n p) i)

end Langlands.Archimedean
