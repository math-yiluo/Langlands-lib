# Matrix models of the Borel data of unitary similitude groups

Let `C : SimilitudeModel S n` be a local model of a unitary similitude group, with
coefficient fields `B_w` indexed by `w ∈ C.unitary.W` and similitude group `C.G`.

* `SimilitudeModel.toPi : C.G →* ∏_w GL_n(B_w)` sends an element to the tuple of its
  components (`toPi_injective`).
* `adjoint_entry`: in these coordinates the adjoint is the conjugate transpose about the
  antidiagonal, with the conjugate taken from the component `w̄`.
* `twistPi`: the inverse adjoint `x ↦ (x^*)⁻¹`, an automorphism of the product. It preserves
  the upper unipotent, the lower unipotent and the monomial elements (`twistPi_mem_piUpper`,
  `twistPi_mem_piLower`, `twistPi_isPiMonomial`), because transposition about the
  antidiagonal maps upper triangular matrices to upper triangular matrices.
* `twistPi_toPi`: for `g ∈ C.G` with multiplier `λ`, `twistPi (toPi g) = λ⁻¹ · toPi g`;
  conversely `mem_similitudes_of_twistPi`: an element of the product satisfying this
  equation for a unit `μ` comes from `C.G`.
* `mem_N_iff_toPi_mem_piUpper`, `mem_B_iff_toPi`, `mem_T_iff_toPi`: the unipotent radical `C.N`, the Borel
  `C.B` and the torus `C.T` are the preimages of the upper unipotent, the upper triangular
  and the diagonal elements.
* `exists_normalForm`: every `g ∈ C.G` is `u m v` with `u, v ∈ C.N`, `m ∈ C.G` monomial in
  every component and `m v m⁻¹` lower unipotent. The normal form of `toPi g` in the product
  (`GeneralLinear.BruhatNormalForm.pi_exists_normalForm`) is unique, and `twistPi` maps it to
  the normal form of `λ⁻¹ toPi g`; by `NormalFormFixed.fixed_of_normalForm` the outer
  factors are fixed by `twistPi` and the middle one is multiplied by `λ⁻¹`, so all three
  come from `C.G`.
* `blockScalar P`: the diagonal element with the scalar `k + 1` on the `k`-th block of the
  standard Levi shape `P`; `mem_standardLevi_iff_comm`: an element lies in the standard Levi
  subgroup `C.standardLevi P` exactly when it commutes with `blockScalar P` (the scalars of
  different blocks are distinct in characteristic zero). `normalForm_mem_standardLevi`: the
  factors of the normal form of an element of the Levi lie in the Levi, since conjugation by
  `blockScalar P` fixes the element and preserves the three kinds of factors.
* `regularElement h2` (for `h2 : IsUnit (2 : S)`): the element `diag(1, 2, …, 2^{n-1})` in
  every component, of multiplier `2^{n-1}` (`regularUnit_mem`); it lies in `C.T` and its
  diagonal entries are pairwise distinct (`regularElement_injective`).

## Matrix models

`principalSeriesMatrixModel h2` is a `BorelData.MatrixModel` of `C.principalSeriesBorel`
given by `toPi`, and `standardLeviMatrixModel h2 P` is one of
`C.standardLeviPrincipalSeriesBorel P` (the restriction to the closed Levi subgroup, with
the Bruhat factorization from `normalForm_mem_standardLevi`).
