# Jacquet modules of unramified principal series of unitary similitude groups

For a similitude model `C : SimilitudeModel S n`, the similitude group `C.G` is realized in
`∏_w GL_n(B_w)` by `C.toPi`, and the similitude equation reads
`twistPi (toPi g) = λ(g)⁻¹ · toPi g`, where `twistPi` is the inverse adjoint
(`SimilitudeMatrixModel`).

## The inverse transpose automorphism

* `transposePi`: the componentwise inverse transpose `y ↦ (yᵀ)⁻¹`.
* `twistPi_transposePi`: it commutes with the inverse adjoint. In coordinates both sides
  send `y` to the matrix with entries `c_w(y_{w̄}(i.rev, j.rev))`.
* `transposePi_scalar`: it sends the scalar `μ` to `μ⁻¹`.
* Hence `transposePi (toPi g)` satisfies the similitude equation with multiplier `λ(g)⁻¹`
  (`transposePi_toPi_mem`), which defines `inverseTransposeFun : C.G → C.G` with
  `toPi_inverseTransposeFun` and `multiplier_inverseTransposeFun`. It is an involutive
  automorphism `inverseTransposeAut` and, as `toPi` is a closed embedding, a continuous one,
  `inverseTransposeContinuousAut` (over a Hausdorff topological ring `S`, `n ≠ 0`).
* `mem_standardLevi_iff_inverseTransposeFun`: it preserves every standard Levi subgroup, since
  `g` lies in the Levi exactly when `toPi g` commutes with the block scalar
  (`mem_standardLevi_iff_comm`) and the inverse transpose of the block scalar is its inverse
  (`transposePi_blockScalar`).
* `mem_oppositeRadical_iff`: the opposite unipotent radical is the preimage of the lower
  unipotent elements.

## Factors along a Bruhat cell

`exists_toPi_eq_of_factorization`: let `x, u ∈ C.G` with `u` upper unipotent, and
`toPi u = a b` with `a ∈ U ∩ c U c⁻¹`, `b ∈ U ∩ c Ū c⁻¹` in `∏_w GL_n(B_w)`, `c = toPi x`.
Then `a = toPi g` for some `g` of multiplier one. Proof: the scalar
`λ(u)⁻¹ = twistPi(toPi u) · (toPi u)⁻¹` is upper unipotent, hence `1`
(`scalar_eq_one_of_mem_piUpper`), so `twistPi` fixes `a b`. It preserves both cell subgroups
(it preserves upper and lower unipotent elements, and commutes with conjugation by `c` up to
the central scalar `λ(x)`: `twistPi_conj`), and they meet trivially
(`conjInter_inf_eq_bot`). By `GeneralLinear.BruhatNormalForm.NormalFormFixed.fixed_of_factorization`
it fixes `a`, so `a` satisfies the similitude equation with multiplier one
(`mem_similitudes_of_twistPi`).

`exists_toPi_eq_of_factorization_standardLevi`: if moreover `x` and `u` lie in a standard Levi,
so does `g`. The same argument with conjugation by the block scalar shows that `a` commutes
with it. Conjugation by the block scalar preserves upper and lower unipotent elements
(`blockScalar_conj_mem_piUpper`, `blockScalar_conj_mem_piLower`), commutes with conjugation
by `toPi x`, and fixes `toPi u`.

## Main results

Over a Hausdorff topological ring `S` in which `2` is a unit, with `n ≠ 0`:

* `principalSeriesBorel_jacquetStatement h2 : C.principalSeriesBorel.JacquetStatement`;
* `standardLeviPrincipalSeriesBorel_jacquetStatement h2 P :
  (C.standardLeviPrincipalSeriesBorel P).JacquetStatement`.

Both apply `BorelData.MatrixModel.jacquetStatement_of_inverseTranspose` to the matrix models
`principalSeriesMatrixModel` and `standardLeviMatrixModel`. On the Levi, the automorphism is
the restriction of `inverseTransposeContinuousAut`
(`Aubert.General.GroupTransport.subgroupEquiv`). The remaining inputs are proved in the
Library:

* Iwasawa compactness of `P \ G`: `compactSpace_leftQuotient_B`,
  `compactSpace_leftQuotient_standardLevi`;
* the unipotent radical is a limit of compact subgroups:
  `principalSeriesBorel_isLimitOfCompactSubgroups`,
  `standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups`;
* the Levi projection is continuous: `continuous_principalSeriesBorel_projection`,
  `continuous_standardLeviPrincipalSeriesBorel_projection`.

The result is the description of the Jacquet module of an unramified principal series by the
Bruhat filtration, Casselman, *The unramified principal series of p-adic groups I. The
spherical function*, Compositio Math. 40 (1980), §2, p. 395 (referring to Casselman's notes
on admissible representations, §6.3 and Theorem 6.3.5), here proved for the similitude
groups of unramified Hermitian forms and their standard Levi subgroups.
