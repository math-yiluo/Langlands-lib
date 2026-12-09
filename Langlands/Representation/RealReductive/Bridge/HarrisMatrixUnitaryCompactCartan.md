# The diagonal compact Cartan subalgebra of `U(n - 1, 1)` and its roots

Module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryCompactCartan`,
namespace `Langlands.RealReductive`.

Let `R₀ = (clozelNoncompactUnitary n).zeroReductive (clozelNoncompactUnitary_isInnerType n)`.
Its real Lie algebra `𝔤₀ = 𝔲(n - 1, 1)` consists of the matrices `X` with `σ X = -X`, where
`σ = harrisArchimedeanInvolution n Unit ()` is `X ↦ J X* J` and `J = signatureMatrix n (n - 1)`
(`mem_zeroReductive_lieAlgebra_iff_sigma`). This module shows that the diagonal matrices in `𝔤₀`
form a compact Cartan subalgebra `𝔱`. It writes every real-linear form on `𝔱` in diagonal
coordinates and determines the roots, root spaces and compact roots of `𝔱` (in the sense of the
module `Langlands.Representation.RealReductive.HarishChandraParameter`) in matrix terms. Matrices
of elements of `ℂ ⊗_ℝ 𝔤₀` are read through `harrisZeroLieHom n`, the complexified inclusion into
`𝔤𝔩_n(ℂ) = HarrisUnitaryLieAlgebra n Unit`, which is bijective (`harrisZeroLieHom_bijective`,
module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryComplexLieAlgebra`). The
result is the standard description of the roots `e_a - e_b` of the diagonal Cartan subalgebra of
`𝔲(p, q)`, for the notions of root, root space and compact root of Knapp 1986, Chapter IX. There,
`e_a - e_b` is compact exactly when `a` and `b` lie in the same block of the signature.

## The compact Cartan subalgebra

- `Matrix.IsDiag.commute'`: diagonal complex matrices commute (`diagonal_mul_diagonal`).
- `harrisDiagonalCartan n` (written `𝔱`): the real Lie subalgebra of `𝔤₀` of elements whose
  matrix is diagonal. Diagonal matrices are closed under sums and real multiples. Brackets of
  diagonal matrices vanish by the previous item. `mem_harrisDiagonalCartan` unfolds membership.
- `harrisDiagonalMatrix n X`: the matrix of `X ∈ 𝔱`; it is diagonal
  (`isDiag_harrisDiagonalMatrix`).
- `re_zeroReductive_lieAlgebra_diag n X a`: diagonal entries of matrices in `𝔤₀` are purely
  imaginary. The `(a, a)` entry of `σ X = -X` reads `J_aa conj(X_aa) J_aa = -X_aa`, and
  `J_aa² = 1` (`signatureMatrix_sq`). So `conj(X_aa) = -X_aa`.
- `harrisDiagonalLie n t`: the element `diag(i t₁, …, i tₙ)` of `𝔤₀` for `t ∈ ℝⁿ`. The condition
  `σ X = -X` is checked entrywise.
- `harrisDiagonalElement n : ℝⁿ →ₗ[ℝ] 𝔱`, `t ↦ diag(i t)`, with matrix
  `harrisDiagonalMatrix_element`.
- `harrisDiagonalElement_im n X`: every `X ∈ 𝔱` is `diag(i t)` with `t_a = Im X_aa`. This uses
  the preceding item on real parts.
- `IsLieAbelian 𝔱` (instance): `𝔱` is abelian.
- `harrisDiagonalCartan_normalizer n`: `𝔱` is self-normalizing. If `X` normalizes `𝔱`, then
  `[X, D]` is diagonal for `D = diag(i·0, i·1, …, i·(n - 1))`. Its `(a, b)` entry
  `X_ab · i (b - a)` therefore vanishes for `a ≠ b`, so `X` is diagonal.
- `isCompactCartan_harrisDiagonalCartan n`: **`𝔱` is a compact Cartan subalgebra of `R₀`**
  (`IsCompactCartan`). It is a Cartan subalgebra, since it is abelian, hence nilpotent, and
  self-normalizing. It lies in `realKAlgebra`, because diagonal matrices commute with the
  diagonal matrix `J` (`mem_realKAlgebra_iff_mem_compactLie`).

## Forms on `𝔱`

- `harrisDiagonalMatrix_add`, `harrisDiagonalMatrix_smul`: the matrix depends linearly on `X`.
- `harrisDiagonalMatrix_single n r p`: the `(p, p)` entry of `diag(i e_r)` is `i` if `p = r`
  and `0` otherwise.
- `harrisDiagonalForm n : ℂⁿ →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)`: **the form `X ↦ Σ_a w_a X_aa`** for `w ∈ ℂⁿ`
  (`harrisDiagonalForm_apply`). On `diag(i t)` it is `Σ_a w_a i t_a`
  (`harrisDiagonalForm_element`).
- `eq_harrisDiagonalForm n ν`: every real-linear form `ν` on `𝔱` is the diagonal form with
  coefficients `w_a = -i ν(diag(i e_a))`. By `harrisDiagonalElement_im` it suffices to compare
  the two forms after composing with `harrisDiagonalElement n`. Two linear maps on `ℝⁿ` agree when
  they agree on the standard basis (`Basis.ext`). At `e_a` the right-hand side is
  `(-i ν(diag(i e_a))) · i = ν(diag(i e_a))`.

## Roots

- `harrisDiagonalRoot n a b`: **the form `e_a - e_b`**, the diagonal form with coefficients
  `Pi.single a 1 - Pi.single b 1`. It sends `X` to `X_aa - X_bb` (`harrisDiagonalRoot_apply`),
  and `diag(i e_r)` to `i [a = r] - i [b = r]` (`harrisDiagonalRoot_single`).
- `harrisDiagonalRoot_ne_zero n hab`: `e_a - e_b ≠ 0` for `a ≠ b`; its value at `diag(i e_a)` is
  `i`. `harrisDiagonalRoot_self n a`: `e_a - e_a = 0`.
- `harrisDiagonalRoot_inj n hab h`: if `a ≠ b` and `e_a - e_b = e_p - e_q`, then `p = a` and
  `q = b`. Compare the values at `diag(i e_a)` and `diag(i e_b)`, which are `i` and `-i` on the
  left.
- `harrisZeroLieHom_lie_diagonal_entry n X Y p q`: for `X ∈ 𝔱` and `Y ∈ ℂ ⊗_ℝ 𝔤₀` with matrix
  `M`, the `(p, q)` entry of the matrix of `[1 ⊗ X, Y]` is `(X_pp - X_qq) M_pq`. The map
  `harrisZeroLieHom n` is a Lie homomorphism sending `1 ⊗ X` to `X`
  (`harrisZeroLieHom_one_tmul`). The bracket in `𝔤𝔩_n(ℂ)` is the commutator, and `X` is
  diagonal.
- `mem_rootSpace_harrisDiagonalCartan_iff n`: **`Y` lies in the root space of `α`** exactly when
  `(X_pp - X_qq) M_pq = α(X) M_pq` for every `X ∈ 𝔱` and all `p, q`. The defining identity
  `[1 ⊗ X, Y] = α(X) Y` (`mem_rootSpace`) may be tested after the injective map
  `harrisZeroLieHom n`, entrywise by the previous item.
- `eq_harrisDiagonalRoot_of_mem_rootSpace n hY hpq`: if `Y` lies in the root space of `α` and
  `M_pq ≠ 0`, then `α = e_p - e_q`. Cancel `M_pq`.
- `harrisZeroLieHom_symm_harrisRootVector n a b`: the element of `ℂ ⊗_ℝ 𝔤₀` corresponding under
  `harrisZeroLieEquiv n` to the matrix unit `E_ab = harrisRootVector () a b` has matrix `E_ab`.
- `mem_rootSpace_harrisDiagonalRoot_iff n hab`: **for `a ≠ b`, the root space of `e_a - e_b` is
  the line through `E_ab`**: `Y` lies in it exactly when its matrix is `z E_ab` for some
  `z ∈ ℂ`. If `M_pq ≠ 0`, then `e_a - e_b = e_p - e_q` by the previous items, so `(p, q) = (a, b)`
  by `harrisDiagonalRoot_inj`. Hence `M = M_ab E_ab`. Conversely `z E_ab` satisfies the entrywise
  condition, since its only nonzero entry is at `(a, b)`.
- `isRoot_harrisDiagonalCartan_iff n α`: **the roots of `𝔱` are exactly the forms `e_a - e_b`
  with `a ≠ b`** (`IsRoot`). A nonzero element of the root space has a nonzero matrix entry
  `M_pq`. Then `α = e_p - e_q`, and `p ≠ q` because `α ≠ 0`. Conversely, `e_a - e_b` is nonzero
  and its root space contains the element with matrix `E_ab`, which is nonzero.
- `isCompactRoot_harrisDiagonalRoot_iff n hab`: **for `a ≠ b`, `e_a - e_b` is a compact root**
  (`IsCompactRoot`: its root space lies in `R₀.kAlgebra`) **exactly when `E_ab` lies in the
  compact Lie algebra** `harrisUnitaryCompactLie n Unit ()`. This holds because the root space is
  the line through `E_ab`, and `harrisZeroLieHom n` carries `kAlgebra` exactly onto the compact
  Lie algebra (`harrisZeroLieHom_mem_compactLie_iff`).
- `harrisRootVector_mem_compactLie_iff n a b`: `E_ab` lies in the compact Lie algebra exactly
  when `J_aa = J_bb`, that is, when `a` and `b` lie in the same block of the signature `(n - 1, 1)`.
  This uses `mem_harrisUnitaryCompactLie_iff_entries`: a matrix commutes with `J` exactly when
  its entries vanish at the positions `(p, q)` with `J_pp ≠ J_qq`.

## References

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, Chapter IX (roots, compact roots and root spaces of a
  compact Cartan subalgebra).
