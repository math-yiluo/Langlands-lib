import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Parthasarathy's Dirac inequality

Let `𝔤₀ = 𝔨₀ ⊕ 𝔭₀` be a Cartan decomposition of a real Lie algebra with a nondegenerate
invariant symmetric bilinear form `B`, negative definite on `𝔨₀` and positive definite on
`𝔭₀`. Fix a `B`-orthonormal basis `x₁, …, x_m` of `𝔭₀` (`B(x_a, x_b) = δ_ab`) and a basis
`y₁, …, y_l` of `𝔨₀` with `B(y_i, y_j) = -δ_ij`. Let `π` be a representation of `𝔤₀` on a
complex inner product space `V` by skew-Hermitian operators (the infinitesimal action of a
unitary representation on its `K`-finite vectors), and let `γ₁, …, γ_m` be skew-Hermitian
`N × N` matrices with `γ_a γ_b + γ_b γ_a = -2 δ_ab` (a module `ℂᴺ` for the Clifford algebra
of `(𝔭₀, B)`, for instance the spin module). On `V ⊗ ℂᴺ`, modelled as `Fin N → V`, the
Dirac operator is `D = ∑_a π(x_a) ⊗ γ_a`.

With `Ω_𝔤 = ∑_a x_a² - ∑_i y_i²` (the Casimir element of `B`),
`σ(Y) = -¼ ∑_{a,b} B([Y, x_a], x_b) γ_b γ_a` (the lift of `ad Y|𝔭₀` to the Clifford algebra),
`Ω_𝔨Δ = -∑_i (π(y_i) ⊗ 1 + 1 ⊗ σ(y_i))²` (the Casimir element of `𝔨₀` in the diagonal
action) and `σ(Ω_𝔨) = -∑_i σ(y_i)²`:

* `D² = -π(Ω_𝔤) ⊗ 1 + Ω_𝔨Δ - 1 ⊗ σ(Ω_𝔨)` (Borel–Wallach 2000, II.6.10–6.11, printed
  p. 46);
* `D` is symmetric, so `⟨D² w, w⟩ = ‖D w‖² ≥ 0`, which is Parthasarathy's inequality
  `Re ⟨(Ω_𝔨Δ - π(Ω_𝔤) ⊗ 1 - 1 ⊗ σ(Ω_𝔨)) w, w⟩ ≥ 0` (Parthasarathy 1972; Borel–Wallach
  2000, proof of II.6.12, printed pp. 46–47; Vogan–Zuckerman 1984, Lemma 4.2, printed
  p. 68).

This file defines these operators and states the result; it does not prove it.
-/

noncomputable section

namespace Langlands.RealReductive.Dirac

open scoped InnerProductSpace

set_option autoImplicit false

universe u v

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `x : Fin m → 𝔤` and `y : Fin l → 𝔤` are orthonormal frames of a Cartan decomposition
`𝔤 = 𝔨 ⊕ 𝔭` for the bilinear form `B`: `B` is symmetric and invariant,
`B(x_a, x_b) = δ_ab`, `B(y_i, y_j) = -δ_ij`, `B(x_a, y_i) = 0`, the two frames together span
`𝔤`, and with `𝔨 = span y`, `𝔭 = span x` one has `[𝔨, 𝔨] ⊆ 𝔨`, `[𝔨, 𝔭] ⊆ 𝔭`,
`[𝔭, 𝔭] ⊆ 𝔨`. -/
structure IsCartanFrame {m l : ℕ} (B : LinearMap.BilinForm ℝ 𝔤) (x : Fin m → 𝔤)
    (y : Fin l → 𝔤) : Prop where
  symm : ∀ X Y : 𝔤, B X Y = B Y X
  invariant : ∀ X Y Z : 𝔤, B ⁅X, Y⁆ Z = B X ⁅Y, Z⁆
  orthonormal_p : ∀ a b, B (x a) (x b) = if a = b then 1 else 0
  orthonormal_k : ∀ i j, B (y i) (y j) = if i = j then -1 else 0
  orthogonal : ∀ a i, B (x a) (y i) = 0
  span_eq_top : Submodule.span ℝ (Set.range x ∪ Set.range y) = ⊤
  bracket_kk : ∀ i j, ⁅y i, y j⁆ ∈ Submodule.span ℝ (Set.range y)
  bracket_kp : ∀ i a, ⁅y i, x a⁆ ∈ Submodule.span ℝ (Set.range x)
  bracket_pp : ∀ a b, ⁅x a, x b⁆ ∈ Submodule.span ℝ (Set.range y)

/-- `π` is a representation of the real Lie algebra `𝔤` on the complex inner product space
`V` by skew-Hermitian operators. -/
structure IsSkewRepresentation (π : 𝔤 → Module.End ℂ V) : Prop where
  map_add : ∀ X Y : 𝔤, π (X + Y) = π X + π Y
  map_smul : ∀ (r : ℝ) (X : 𝔤), π (r • X) = (r : ℂ) • π X
  map_lie : ∀ X Y : 𝔤, π ⁅X, Y⁆ = π X * π Y - π Y * π X
  skew : ∀ (X : 𝔤) (v w : V), ⟪π X v, w⟫_ℂ = -⟪v, π X w⟫_ℂ

/-- `γ₁, …, γ_m` are skew-Hermitian matrices with `γ_a γ_b + γ_b γ_a = -2 δ_ab`, so that
`x_a ↦ γ_a` makes `ℂᴺ` a module for the Clifford algebra of `(𝔭, B)` on which `𝔭` acts by
skew-Hermitian operators. -/
structure IsCliffordFamily {m N : ℕ} (γ : Fin m → Matrix (Fin N) (Fin N) ℂ) : Prop where
  anticomm : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then (-2 : ℂ) else 0) • 1
  skew : ∀ a, (γ a).conjTranspose = -γ a

/-- The operator `T ⊗ 1` on `V ⊗ ℂᴺ = (Fin N → V)`. -/
def leftTensor {N : ℕ} (T : Module.End ℂ V) (w : Fin N → V) : Fin N → V :=
  fun i => T (w i)

/-- The operator `1 ⊗ M` on `V ⊗ ℂᴺ = (Fin N → V)`. -/
def rightTensor {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → V) : Fin N → V :=
  fun i => ∑ j, M i j • w j

/-- The inner product `∑_i ⟨w_i, w'_i⟩` of `V ⊗ ℂᴺ = (Fin N → V)`. -/
def tensorInner {N : ℕ} (w w' : Fin N → V) : ℂ :=
  ∑ i, ⟪w i, w' i⟫_ℂ

/-- The Dirac operator `D = ∑_a π(x_a) ⊗ γ_a` on `V ⊗ ℂᴺ`. -/
def diracOperator {m N : ℕ} (π : 𝔤 → Module.End ℂ V) (x : Fin m → 𝔤)
    (γ : Fin m → Matrix (Fin N) (Fin N) ℂ) (w : Fin N → V) : Fin N → V :=
  ∑ a, leftTensor (π (x a)) (rightTensor (γ a) w)

/-- The Casimir element `Ω_𝔤 = ∑_a x_a² - ∑_i y_i²` of `B` acting through `π`. -/
def casimirOperator {m l : ℕ} (π : 𝔤 → Module.End ℂ V) (x : Fin m → 𝔤) (y : Fin l → 𝔤) :
    Module.End ℂ V :=
  ∑ a, π (x a) * π (x a) - ∑ i, π (y i) * π (y i)

/-- The spin action `σ(Y) = -¼ ∑_{a,b} B([Y, x_a], x_b) γ_b γ_a` of `Y ∈ 𝔨` on `ℂᴺ`, the
element of the Clifford algebra lifting `ad Y|𝔭`: it is the representation
`σ(E_ij - E_ji) = -½ γ(v_i) γ(v_j)` of `𝔰𝔬(𝔭)` of Borel–Wallach 2000, II.6.3 (printed
p. 42), composed with `Y ↦ ad Y|𝔭`. -/
def spinMatrix {m N : ℕ} (B : LinearMap.BilinForm ℝ 𝔤) (x : Fin m → 𝔤)
    (γ : Fin m → Matrix (Fin N) (Fin N) ℂ) (Y : 𝔤) : Matrix (Fin N) (Fin N) ℂ :=
  (-(1 / 4 : ℂ)) • ∑ a, ∑ b, ((B ⁅Y, x a⁆ (x b) : ℝ) : ℂ) • (γ b * γ a)

/-- The Casimir element `σ(Ω_𝔨) = -∑_i σ(y_i)²` of `𝔨` acting on `ℂᴺ` through `σ`. -/
def spinCasimir {m l N : ℕ} (B : LinearMap.BilinForm ℝ 𝔤) (x : Fin m → 𝔤) (y : Fin l → 𝔤)
    (γ : Fin m → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  -∑ i, spinMatrix B x γ (y i) * spinMatrix B x γ (y i)

/-- The Casimir element `Ω_𝔨Δ = -∑_i (π(y_i) ⊗ 1 + 1 ⊗ σ(y_i))²` of `𝔨` in the diagonal
action on `V ⊗ ℂᴺ`. -/
def diagonalCasimir {m l N : ℕ} (B : LinearMap.BilinForm ℝ 𝔤) (π : 𝔤 → Module.End ℂ V)
    (x : Fin m → 𝔤) (y : Fin l → 𝔤) (γ : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → V) : Fin N → V :=
  -∑ i, (fun u : Fin N → V =>
      leftTensor (π (y i)) u + rightTensor (spinMatrix B x γ (y i)) u)
    ((fun u : Fin N → V =>
      leftTensor (π (y i)) u + rightTensor (spinMatrix B x γ (y i)) u) w)

/-- **Parthasarathy's Dirac inequality** (Parthasarathy 1972; Borel–Wallach 2000, II.6.10,
II.6.11 and the proof of II.6.12, printed pp. 46–47; Vogan–Zuckerman 1984, Lemma 4.2,
printed p. 68). For orthonormal
frames `x` of `𝔭` and `y` of `𝔨` of a Cartan decomposition, a representation `π` of `𝔤` by
skew-Hermitian operators on a complex inner product space `V`, and a skew-Hermitian Clifford
family `γ` on `ℂᴺ`:
(1) the Dirac operator `D = ∑_a π(x_a) ⊗ γ_a` satisfies
`D² = -π(Ω_𝔤) ⊗ 1 + Ω_𝔨Δ - 1 ⊗ σ(Ω_𝔨)` on `V ⊗ ℂᴺ`;
(2) for every `w ∈ V ⊗ ℂᴺ`, `Re ⟨(Ω_𝔨Δ - π(Ω_𝔤) ⊗ 1 - 1 ⊗ σ(Ω_𝔨)) w, w⟩ ≥ 0`. -/
def DiracInequalityStatement : Prop :=
  ∀ (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (V : Type v) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (m l N : ℕ) (B : LinearMap.BilinForm ℝ 𝔤) (x : Fin m → 𝔤)
    (y : Fin l → 𝔤) (π : 𝔤 → Module.End ℂ V) (γ : Fin m → Matrix (Fin N) (Fin N) ℂ),
    IsCartanFrame B x y → IsSkewRepresentation π → IsCliffordFamily γ →
    (∀ w : Fin N → V,
      diracOperator π x γ (diracOperator π x γ w) =
        -leftTensor (casimirOperator π x y) w + diagonalCasimir B π x y γ w -
          rightTensor (spinCasimir B x y γ) w) ∧
    (∀ w : Fin N → V,
      0 ≤ (tensorInner (diagonalCasimir B π x y γ w - leftTensor (casimirOperator π x y) w -
          rightTensor (spinCasimir B x y γ) w) w).re)

end Langlands.RealReductive.Dirac
