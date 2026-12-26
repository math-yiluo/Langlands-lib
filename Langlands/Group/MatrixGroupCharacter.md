# Continuous characters of a connected matrix group trivial on a centralizer

The module `Langlands.Group.MatrixGroupCharacter` proves that a continuous character of a
connected, polynomially defined subgroup `H ≤ GL_n(ℂ)` is trivial once it is trivial on the
centralizer in `H` of a simultaneously diagonalizable subset of `H`. The typical use: `H` is the
complex points of a connected reductive dual group and the subset is a maximal torus. That torus
is its own centralizer, so a continuous character trivial on the maximal torus is trivial.

## Conjugation as a diagonalizable endomorphism

- `MatrixTorusFixingInner.conjLinear t` is the complex linear endomorphism `X ↦ t X t⁻¹` of `Matrix (Fin n) (Fin n) ℂ`;
  `conjC_apply` unfolds it and `conjC_mul` says `conjLinear (t u) = conjLinear t ∘ conjLinear u`.
- `conjC_eigenvector`: if `p t p⁻¹ = diag d`, then `p⁻¹ E_{ik} p` is an eigenvector of
  `conjLinear t` with eigenvalue `d i / d k`. Here `E_{ik}` is the matrix unit `single i k 1`.
- `iSup_eigenspace_conjC_eq_top`: under the same hypothesis the eigenspaces of `conjLinear t` span the
  whole matrix space, since the matrices `p⁻¹ E_{ik} p` form a basis.

## The main theorem

`eq_one_of_trivial_on_centralizer`: let `H ≤ GL_n(ℂ)` be a subgroup with
`IsPolynomiallyDefined H` whose underlying set is connected. Let `T ⊆ H` be a set of matrices and
`p` one matrix with `p t p⁻¹` diagonal for every `t ∈ T`. Let `φ : H →* ℂˣ` be a homomorphism
with `x ↦ (φ x : ℂ)` continuous and `φ g = 1` for every `g ∈ H` that commutes with every element
of `T`. Then `φ = 1`.

The proof works with the complex Lie algebra `lieAlgebra H hH` of
`Langlands.Group.MatrixGroupLieAlgebra`.

1. The kernel `K` of `φ`, viewed as a subgroup of `GL_n(ℂ)`, is closed: it is the image under the
   closed embedding `H → GL_n(ℂ)` of the preimage of `1` under a continuous map. Let
   `N = Langlands.LinearLieGroup.lieSubmodule K` be its real Lie algebra.
2. Elements of `T` commute pairwise, since they are simultaneously conjugate to diagonal
   matrices.
3. Eigenvectors with eigenvalue other than `1` lie in `N`. Let `Y` be in the Lie algebra of `H`
   with `t Y t⁻¹ = μ Y`, `t ∈ T`, `μ ≠ 1`. Then `ψ(w) = φ(exp (w Y))` is a homomorphism from
   `(ℂ, +)` to `ℂˣ`. Conjugating by `t` gives `ψ(μ w) = ψ(w)`. Since `μ - 1` is invertible, every
   `w` has the form `μ v - v`, so `ψ` is trivial and `exp (s Y) ∈ K` for all real `s`.
4. Induction on the dimension of a complex subspace `V` of the Lie algebra of `H` that is stable
   under `conjLinear t` for every `t ∈ T`, proving `V ⊆ N`. If every `conjLinear t` fixes `V` pointwise,
   then `exp (s X)` commutes with `T` for `X ∈ V`, so `φ` kills it by hypothesis. Otherwise some
   `conjLinear t` moves a vector of `V`. Since `conjLinear t` is diagonalizable, `V` is the sum of its
   intersections with the eigenspaces of `conjLinear t` (Mathlib's
   `Submodule.inf_iSup_genEigenspace`). The pieces with eigenvalue `≠ 1` lie in `N` by step 3.
   The fixed piece is a proper subspace, again stable under all of `T` because `T` is
   commutative, so the induction hypothesis applies to it.
5. The Lie algebra of `H` is stable under conjugation by `T ⊆ H` (`conj_mem_lieAlgebra`), so
   step 4 applied to it gives `lieAlgebra H hH ⊆ N`. Hence `K` contains `exp X` for every `X` in
   the Lie algebra of `H`. Since `H` is connected, `le_of_forall_expUnit_mem` gives `H ≤ K`, that
   is, `φ = 1`.
