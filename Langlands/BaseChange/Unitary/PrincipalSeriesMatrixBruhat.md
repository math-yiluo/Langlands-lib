# Bruhat data for Borel data realized in products of general linear groups

`PrincipalSeries.BorelData.MatrixModel B n L` records a realization of Borel data
`B = (M, U, P)` of a group `G` inside a product `∏_s GL_n(L_s)` of general linear groups over
fields:

* an injective homomorphism `toHom : G →* ∏_s GL_n(L_s)`;
* `M`, `U` and `P` are the preimages of the diagonal, the upper unipotent and the upper
  triangular elements (`mem_M_iff`, `mem_U_iff`, `mem_P_iff`);
* `regular`: some `t ∈ M` has, in every component, pairwise distinct diagonal entries;
* `bruhat`: every `g ∈ G` is `p m q` with `p, q ∈ P` and `toHom m` monomial in every
  component.

## Consequences

* `M_le_centralizer`, `mem_M_of_mem_centralizer`: `M` is its own centralizer (a matrix
  commuting with the regular element is diagonal); `M_le_P`.
* `isPiMonomial_of_mem_normalizer`, `mem_normalizer_of_isPiMonomial`: the normalizer of `M`
  consists of the elements with monomial image: an element normalizing `M` conjugates the
  regular element to a diagonal matrix, which forces its image to be monomial
  (`GeneralLinear.isMonomial_of_conj_diag`); conversely conjugation by a monomial matrix
  permutes the diagonal entries.
* `finite_W` (for finite `S`): the Weyl group `B.W` (the normalizer of `M` modulo the centralizer) is finite, since it
  injects into `∏_s S_n` by the permutation parts.
* `bijective_doubleCoset`: for a section `rep` of `N_G(M) → B.W`, the map
  `w ↦ P (rep w)⁻¹ P` is a bijection onto `P \ G / P`. Surjectivity is `bruhat` (a monomial
  element normalizes `M` and has the Weyl class of its representative up to `M ⊆ P`);
  injectivity holds because two monomial matrices in one double coset of the upper
  triangular group differ by a diagonal matrix
  (`GeneralLinear.monomial_eq_diag_mul_of_mem_doubleCoset`), so the two representatives
  have the same Weyl class (`mk_eq_mk_of_inv_mul_mem`).
* `conj_mem_U`: for `x ∈ N_G(M)` and `h ∈ U` with `x⁻¹ h x ∈ P`, already `x⁻¹ h x ∈ U`
  (`GeneralLinear.monomial_conj_mem_upperUnipotent`: a monomial conjugate of an upper
  unipotent matrix that is upper triangular is upper unipotent).
* `restrict`: a matrix model of `B` restricts to one of `B.restrict H` for a closed
  subgroup `H ⊇ M` in which the Bruhat factorization can be taken.

## Main result

`BorelData.jacquetStatement_of_matrixModel`: for `G` locally compact, Hausdorff,
σ-compact and nonarchimedean with `P \ G` compact, `S` finite, a matrix model `X`, `U` a
limit of compact subgroups, a continuous Levi projection, and the Haar modulus identity
`δ_B(l) · δ_B(x⁻¹ l x) = cellModulus x l ²` for all `x ∈ N_G(M)` and `l ∈ M`, the statement
`B.JacquetStatement` holds. It applies `BorelData.jacquetStatement_of_bruhat` with an
arbitrary section of `N_G(M) → B.W`, the hypotheses on the Weyl group and the double cosets
being supplied by the consequences above.

The Bruhat decomposition and the structure of the normalizer of the diagonal torus are
classical (Borel, *Linear Algebraic Groups*, §14.12).
