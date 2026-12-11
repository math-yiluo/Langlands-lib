# Iwasawa decomposition of unramified unitary similitude groups

For a similitude model `C` (module `Langlands.BaseChange.Unitary.UnramifiedSimilitude`), this
module proves the Iwasawa decomposition `G = B K` in the following form: every similitude `g`
becomes upper triangular in every coefficient coordinate `w` after right multiplication by an
element of the hyperspecial subgroup `C.K.subgroup`
(`exists_mem_K_upperTriangular`). This is the Iwasawa decomposition with respect to a
hyperspecial maximal compact subgroup, for the upper triangular Borel subgroup; it gives
`G = P K` for every standard parabolic `P` containing that Borel subgroup.

## Adjoint at one coordinate

- `adjoint_apply_congr`: the adjoint of `x` at the coordinate `w` depends only on `x` at the
  conjugate coordinate `bar w`.
- `adjoint_fixed`: at a coordinate fixed by `bar`, the adjoint is the antidiagonal conjugate
  transpose `AntidiagonalCartan.adjoint Fin.revPerm σ_w` for the field automorphism
  `σ_w = C.unitary.fixedConj w h` of that coordinate.
- `isUpperTriangular_adjoint`, `isUpperTriangular_twist`: if `x` is upper triangular at
  `bar w`, then its adjoint, and the twist `σ(x)⁻¹ = (x⁻¹)*`, are upper triangular at `w`
  (the antidiagonal transpose reverses both indices, so it preserves upper triangularity).
- `fixedConj_fixedConj_of_neZero`: `σ_w` is an involution, read off from the involutivity of the
  adjoint on a diagonal matrix concentrated at `w`.
- `valuation_fixedConj_le_one_of_neZero`: `σ_w` preserves the valuation ring, read off from the
  stability of the order under the adjoint.

## The decomposition

`exists_mem_K_upperTriangular g` builds the element `k` of `K` coordinatewise. Write `x` for
the matrix of `g` and `ν` for its multiplier, so that `x x* = ν`.

- At a coordinate fixed by `bar`, `x_w` satisfies `x_w x_w* = ν_w` for the antidiagonal
  Hermitian form, and the Library's antidiagonal Iwasawa decomposition
  (`Langlands.Shimura.AntidiagonalIwasawa.antidiagonalIwasawa`) supplies an integral isometry
  `B_w` with `x_w B_w` upper triangular.
- The coordinates moved by `bar` come in pairs `{w, bar w}`. Order the pair by a fixed
  enumeration of the index set. At the smaller coordinate take an integral matrix `a_w` with
  `x_w a_w` upper triangular (the Iwasawa decomposition of `GL_n` over a local field,
  `GeneralLinear.Iwasawa.exists_mul_upperTriangular`); at the larger coordinate take the
  matching entry of the twist `σ(a)⁻¹`. Then `k k* = 1` on the pair, `k` is integral because
  the twist preserves the integral units (`twist_mem_KH_iff`), and at the larger coordinate
  `x σ(a)⁻¹ = ν σ(x a)⁻¹` is upper triangular by `isUpperTriangular_twist`.

The resulting `k` is a similitude with multiplier `1` whose matrix and inverse matrix are
integral, so it lies in `K` (`mem_K_iff`), and `g k` is upper triangular at every coordinate.
