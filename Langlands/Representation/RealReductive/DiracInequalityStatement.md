# Parthasarathy's Dirac inequality

`Langlands/Representation/RealReductive/DiracInequalityStatement.lean` defines the Dirac
operator of a unitary representation of a real Lie algebra with a Cartan decomposition, and
states the formula for its square together with Parthasarathy's inequality
(`Langlands.RealReductive.Dirac.DiracInequalityStatement`). The file states the result and
does not prove it.

## Setting

The statement is algebraic and is phrased in orthonormal frames.

- `𝔤` is a real Lie algebra and `B` a bilinear form on it. `IsCartanFrame B x y` says that
  `B` is symmetric and invariant (`B([X, Y], Z) = B(X, [Y, Z])`), that `x : Fin m → 𝔤` and
  `y : Fin l → 𝔤` together span `𝔤`, that `B(x_a, x_b) = δ_ab`, `B(y_i, y_j) = -δ_ij` and
  `B(x_a, y_i) = 0`, and that `𝔨 = span y`, `𝔭 = span x` satisfy `[𝔨, 𝔨] ⊆ 𝔨`,
  `[𝔨, 𝔭] ⊆ 𝔭` and `[𝔭, 𝔭] ⊆ 𝔨`. This is a Cartan decomposition `𝔤 = 𝔨 ⊕ 𝔭` with an
  invariant form that is negative definite on `𝔨` and positive definite on `𝔭`, together
  with orthonormal bases of the two pieces. For the Lie algebra of a real reductive group,
  `B` is a positive multiple of the trace form and `𝔨`, `𝔭` are the `±1` eigenspaces of
  the Cartan involution. Such frames always exist, so the frames are only a choice of
  coordinates.
- `IsSkewRepresentation π` says that `π : 𝔤 → End_ℂ(V)` is `ℝ`-linear, satisfies
  `π[X, Y] = π X π Y - π Y π X`, and acts by skew-Hermitian operators on the complex inner
  product space `V`. The infinitesimal action of a unitary representation on its `K`-finite
  vectors (its unitary Harish-Chandra module) is an example. `V` may be
  infinite-dimensional and need not be complete.
- `IsCliffordFamily γ` says that the `N × N` matrices `γ_a` are skew-Hermitian and satisfy
  `γ_a γ_b + γ_b γ_a = -2 δ_ab`. Then `x_a ↦ γ_a` makes `ℂᴺ` a module for the Clifford
  algebra of `(𝔭, B)` on which `𝔭` acts skew-Hermitianly. The spin module of
  Borel–Wallach 2000, II.6.1–6.2 (printed p. 42), with its unitary structure, is such a
  family. The statement allows any such module, not only an irreducible one.

The space `V ⊗ ℂᴺ` is modelled as `Fin N → V`. Here `leftTensor T` is `T ⊗ 1`,
`rightTensor M` is `1 ⊗ M`, and `tensorInner w w' = ∑_i ⟨w_i, w'_i⟩` is the tensor product
inner product.

## The operators

- `diracOperator π x γ` is `D = ∑_a π(x_a) ⊗ γ_a` (Borel–Wallach 2000, II.6.10, printed
  p. 46).
- `casimirOperator π x y` is `π(Ω_𝔤)` with `Ω_𝔤 = ∑_a x_a² - ∑_i y_i²`. This is the
  Casimir element `∑ X_j X^j` of `B` for the basis `x, y` and its `B`-dual basis `x, -y`.
- `spinMatrix B x γ Y` is `σ(Y) = -¼ ∑_{a,b} B([Y, x_a], x_b) γ_b γ_a`. The matrix of
  `ad Y` on `𝔭` in the basis `x` has entries `B([Y, x_a], x_b)`. So `σ` is Borel–Wallach's
  representation `σ(E_ij - E_ji) = -½ γ(v_i) γ(v_j)` of `𝔰𝔬(𝔭)` (II.6.3, printed p. 42)
  composed with `Y ↦ ad Y|𝔭`. It satisfies `[σ(Y), γ(X)] = γ([Y, X])` for `Y ∈ 𝔨`,
  `X ∈ 𝔭`.
- `diagonalCasimir B π x y γ` is `Ω_𝔨Δ = -∑_i (π(y_i) ⊗ 1 + 1 ⊗ σ(y_i))²`. This is the
  Casimir element `∑_i y_i y^i` of `𝔨` for `B|𝔨` (with `B`-dual basis `y^i = -y_i`) acting
  on `V ⊗ ℂᴺ` through the diagonal action
  `π ⊗ 1 + 1 ⊗ σ`. In Borel–Wallach's notation it is `(π ⊗ s)(C_𝔨)`.
- `spinCasimir B x y γ` is `σ(Ω_𝔨) = -∑_i σ(y_i)²`.

## The statement

For such data:

1. `D² = -π(Ω_𝔤) ⊗ 1 + Ω_𝔨Δ - 1 ⊗ σ(Ω_𝔨)` on all of `V ⊗ ℂᴺ`. This is Borel–Wallach 2000,
   II.6.11 (2), printed p. 46, before the scalar `σ(Ω_𝔨)` on the spin module is evaluated
   by II.6.9. The computation uses only the Clifford relations, the Lie bracket relation
   for `π`, `[𝔭, 𝔭] ⊆ 𝔨` and the invariance of `B`.
2. For every `w`, `Re ⟨(Ω_𝔨Δ - π(Ω_𝔤) ⊗ 1 - 1 ⊗ σ(Ω_𝔨)) w, w⟩ ≥ 0`. By (1) the left side is
   `Re ⟨D² w, w⟩`. `D` is symmetric for the tensor product inner product, because each
   `π(x_a) ⊗ γ_a` is a product of two commuting skew-Hermitian operators
   (Borel–Wallach 2000, II.6.11 (1)). So this is `‖D w‖² ≥ 0`. This is Parthasarathy's
   inequality, as used in the proof of Borel–Wallach 2000, II.6.12 (printed pp. 46–47).

On a vector `w` of `V ⊗ ℂᴺ` that spans an irreducible `𝔨`-module, with `Ω_𝔤` acting on `V` by
a scalar, every term is a scalar. Inequality (2) then says that the `𝔨`-type of `w` is
long enough compared with the infinitesimal character. In that form it appears in
Vogan–Zuckerman 1984, Lemma 4.2, printed p. 68, which combines it with the choice of a
particular `𝔨`-type of `V ⊗ ℂᴺ`. This file does not contain that choice.

## Sources

- R. Parthasarathy, Dirac operator and the discrete series, Ann. of Math. 96 (1972), 1–30.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
  of Reductive Groups*, 2nd ed., AMS 2000, II.6.1–6.3 (printed p. 42) and II.6.10–6.12
  (printed pp. 46–47).
- D. Vogan and G. Zuckerman, Unitary representations with non-zero cohomology, Compositio
  Math. 53 (1984), 51–90, Lemma 4.2 (printed p. 68).
