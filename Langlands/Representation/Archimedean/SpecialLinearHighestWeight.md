# Highest weight vectors for representations of `𝔰𝔩_n(ℂ)`

This module fixes some elements of `𝔰𝔩_n(ℂ) = LieAlgebra.SpecialLinear.sl (Fin n) ℂ` and
computes their brackets: root vectors, diagonal elements and a grading element. It decomposes
every trace-zero matrix along these elements. Its main result, `exists_highestWeight`, gives a
highest weight vector with explicit integral weight in every finite-dimensional
representation on a nonzero space. All declarations are in namespace
`Langlands.Archimedean.SpecialLinearWeights`. Lie algebras of endomorphisms carry the
commutator bracket (`LieRing.ofAssociativeRing`). A representation is a Lie algebra
homomorphism `σ : 𝔰𝔩_n(ℂ) →ₗ⁅ℂ⁆ Module.End ℂ F`.

## Definitions

- `Eoff i j`: the matrix unit `E_ij` as an element of `𝔰𝔩_n(ℂ)` if `i ≠ j`, and `0` if
  `i = j` (`val_Eoff`).
- `zeroIdx c`: the index `0 : Fin n`, built from an element `c : Fin n`. This avoids a
  separate case `n = 0`. All `zeroIdx c` are equal (`zeroIdx_eq`).
- `Ed c`: `E_cc - E_00 ∈ 𝔰𝔩_n(ℂ)` (`val_Ed`, `val_Ed_diagonal`). In particular
  `Ed 0 = 0`.
- `hwt n c`: `h_c = -2c + (2/n) Σ_d d`. Its sum over `c` is `0` (`sum_hwt`).
- `H0 n`: the grading element `H₀ = diag(h_0, …, h_{n-1}) ∈ 𝔰𝔩_n(ℂ)` (`val_H0`).
- `wsum a c`, for `a : Fin n → ℕ`: `b_c = Σ_{m ≥ c} a_m`.

## Results

Coercions: `coe_smul`, `coe_add`, `coe_sub`, `coe_sum` compute the underlying matrix of a
scalar multiple, sum, difference and finite sum in `𝔰𝔩_n(ℂ)`.

Brackets:

- `lie_diag_Eoff`: if `D` is the diagonal matrix `diag(d)`, then `[D, E_ij] = (d_i - d_j) E_ij`.
  `lie_diag_diag`: diagonal elements commute.
- `hwt_sub`: `h_i - h_j = 2(j - i)`. Hence `lie_H0_Eoff`: `[H₀, E_ij] = 2(j - i) E_ij`.
- `lie_H0_Ed`: `[H₀, E_cc - E_00] = 0`. `lie_Ed_Ed`: the `E_cc - E_00` commute.
- `val_Ed_sub_Ed`: `(E_ii - E_00) - (E_jj - E_00) = diag(e_i - e_j)`.
  `lie_Eoff_Eoff`: `[E_ij, E_ji] = (E_ii - E_00) - (E_jj - E_00)` for `i ≠ j`.

Decomposition:

- `decomp`: every `X ∈ 𝔰𝔩_n(ℂ)` equals
  `Σ_{i,j} X_ij · Eoff i j + Σ_c X_cc · (E_cc - E_00)`. The diagonal terms
  `Eoff i i` are `0`, and the term `-(Σ_c X_cc) E_00` vanishes because `tr X = 0`.

Representations (for any Lie algebra `L` over `ℂ` and representation `ρ` of `L` on `V`):

- `map_lie_eq`: `ρ(X) ρ(Y) - ρ(Y) ρ(X) = ρ([X, Y])`. `commute_of_lie_eq_zero`: if
  `[X, Y] = 0`, then `ρ(X)` and `ρ(Y)` commute.
- `eigen_shift`: for endomorphisms `A`, `B` of `V` and `κ, c ∈ ℂ`, if `AB - BA = κ B` and
  `A u = c u`, then `A (B u) = (c + κ) B u`.

Common eigenvectors:

- `exists_common_eigenvector`: let `T_i` be pairwise commuting endomorphisms of a
  finite-dimensional complex space, and let `S ≠ 0` be a subspace preserved by `T_i` for
  `i` in a finite set `s`. Then the `T_i`, `i ∈ s`, have a common eigenvector in `S`. The
  proof is by induction on `s`: pass to the intersection of `S` with an eigenspace of one
  `T_a` restricted to `S`.

Weights:

- `wsum_sub_wsum`: `b_c - b_{c+1} = a_c`.
- `exists_highestWeight`: let `σ` be a representation of `𝔰𝔩_n(ℂ)` on a nonzero
  finite-dimensional complex space `F`. Then there are `v ≠ 0` in `F` and natural numbers
  `a_m` such that `σ(E_ij) v = 0` for all `i < j` and
  `σ(E_cc - E_00) v = (b_c - b_0) v` for all `c`, with `b_c = Σ_{m ≥ c} a_m`.

## Proof of `exists_highestWeight`

1. The operator `σ(H₀)` has finitely many eigenvalues, and at least one because `F ≠ 0`. Let
   `c₀` be one of maximal real part, and let `S` be its eigenspace.
2. For `i < j` and `u ∈ S`, `σ(H₀) σ(E_ij) u = (c₀ + 2(j - i)) σ(E_ij) u` by `lie_H0_Eoff`
   and `eigen_shift`. Since `c₀ + 2(j - i)` has larger real part than `c₀`, it is not an
   eigenvalue, so `σ(E_ij) u = 0`.
3. The `σ(E_cc - E_00)` commute with each other and with `σ(H₀)`, so they preserve `S`.
   `exists_common_eigenvector` gives `v ∈ S`, `v ≠ 0`, with
   `σ(E_cc - E_00) v = μ_c v`.
4. For `m + 1 < n`, the triple `σ(E_mm - E_{m+1,m+1})`, `σ(E_{m,m+1})`, `σ(E_{m+1,m})`
   satisfies the `𝔰𝔩₂` relations, `σ(E_{m,m+1}) v = 0` by step 2, and
   `σ(E_mm - E_{m+1,m+1}) v = (μ_m - μ_{m+1}) v`. The Library's `𝔰𝔩₂` integrality lemma
   `Langlands.Archimedean.GLReynolds.sl2_nat` gives `μ_m - μ_{m+1} = k_m ∈ ℕ`. Put
   `a_m = k_m` for `m + 1 < n` and `a_{n-1} = 0`.
5. `μ_0 = 0` because `E_00 - E_00 = 0`. Induction on `c` with `wsum_sub_wsum` gives
   `μ_c = b_c - b_0`.

This is the classical existence of a maximal vector of dominant integral weight in a
finite-dimensional module (J. E. Humphreys, *Introduction to Lie Algebras and Representation
Theory*, Graduate Texts in Mathematics 9, Springer, 1972, §20.2, p. 108, and Theorem 21.1,
p. 112). Humphreys finds the maximal vector with Lie's theorem for the Borel subalgebra. Here
it comes from an extreme eigenvalue of the grading element `H₀` and a common eigenvector of
the commuting diagonal elements, as in steps 1–3. As in Humphreys, integrality comes from
`𝔰𝔩₂` (step 4).
