# Transfer of Jacquet modules with given linear tensor factors

`KPJacquetTensorTransferStatement` states two consequences of J. Zou,
*Local metaplectic correspondence and applications*, Math. Z. 305 (2023),
article 43, [doi:10.1007/s00209-023-03368-6](https://doi.org/10.1007/s00209-023-03368-6),
Proposition 3.10 (2) on p. 13 with its proof on pp. 14–16, and
Proposition 3.4 and Remark 3.3 on p. 10. This file gives the statement only.

## Setup

Take a characteristic-zero nonarchimedean local field `F` containing a primitive
`n`-th root of unity with `n > 0`. The family of covers in the statement uses
`steinbergKPCocycle` with the Hilbert pairing or its inverse, the twist
`determinantTwist H c`, local splittings `D`, and the same faithful coefficient
character `ε` in every rank. Take an irreducible genuine smooth representation
`L` of the rank `r` cover and a linear irreducible smooth representation `π`
of `GL_r(F)` satisfying `IsKPCharacterLift` (Zou's (3.2), which includes
irreducibility and admissibility). Both are essentially square-integrable
modulo the centre, with the cover condition imposed for every Borel Haar measure
on the central quotient. The scalar character `ω` of `π` is trivial on `μ_n(F)`.

For any nonempty block shape `B` of `r`, let `J` and `Jt` be the linear and
covered normalized Jacquet modules along its standard parabolic. The linear
functor uses `LocalFieldData.ofInstances F`, the covered functor uses the
splitting of the unipotent radical in `kpNormalizedJacquet`.

## Conclusions and derivation

* If `J` is zero, `Jt` is zero. Zero is expressed by `Subsingleton` on the
  underlying vector space. This is the vanishing case of Proposition 3.10 (2).
* Suppose `J` is equivalent to the external tensor product of irreducible
  essentially square-integrable representations `τ i` of the linear blocks,
  with scalar characters `χ i`. Then `Jt` is nonzero exactly when each `χ i`
  is trivial on `μ_n(F)`. Indeed this is precisely the extra condition for
  that product to belong to Zou's `Sqrt^(n)` on the Levi. Use Proposition
  3.10 (2) with the one-block composition as source and `B` as refinement.
* In the tensor case, suppose further that `Jt` is a genuine metaplectic
  tensor product of `σ i` for some ambient central character and block map
  data. Suppose each `σ i` lifts to an essentially square-integrable `ρ i`
  whose scalar character `ξ i` is trivial on `μ_n(F)`. Then `τ i` and `ρ i`
  are equivalent for each `i`. The tensor realization gives nonvanishing,
  so Proposition 3.10 (2) identifies `J` as a lift of `Jt`. Proposition 3.4
  also gives the external tensor product of the `ρ i` as a lift. Both
  products satisfy the central condition. Remark 3.3 gives equivalence
  on the Levi, which implies equivalence on each factor by restriction
  to that factor and irreducibility. The determinant-power restrictions in
  `IsGenuineMetaplecticTensorProduct` express the common constituent condition
  for the supplied character. Changing the block map over the same embedding
  by a coefficient character has no effect on those restrictions, since such
  a character factors through the block determinants and kills `n`-th powers.

No tensor decomposition is asserted to exist. The statement applies to a
supplied decomposition for any number of blocks and makes no choice of
segment parameters or of an inverse to the correspondence.
