# Character inputs for Jacquet transfer

`kpJacquetTensorTransfer_of_star` proves `KPJacquetTensorTransferReduction`.
It derives `KPJacquetTensorTransferStatement` under three hypotheses.

* `KPJacquetStarFormulaStatement` gives the character of the normalized
  covered Jacquet module on block stars when the linear Jacquet module is
  zero or a given external tensor product.
* `KPCoveredLeviStarDetectionStatement` detects a nonzero finite-length
  genuine representation of the covered Levi by a nonzero character value
  at a star with regular semisimple block powers.
* `KPTensorStarTraceStatement` compares the character of a metaplectic tensor
  product at such stars with the product of the block character values up
  to a fixed nonzero constant.

This is a deduction from character results in the setting of J. Zou,
*Local metaplectic correspondence and applications*, §3.1, (3.2) on p. 9,
Remark 3.3 and Proposition 3.4 on pp. 10–11, and Proposition 3.10 (2) and
its proof on pp. 13–16 (`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
The character hypotheses use all regular semisimple block powers, including
those outside the separated elliptic chamber of (3.4).

## Proof

First `kpEllipticRootGeometry` establishes two properties of regular
elliptic powers. If `tⁿ = xⁿ` is regular elliptic, `t` and `x` commute in
its abelian centralizer. Their quotient is `n`-torsion. The centralizer
algebra is the field obtained by adjoining a root of the characteristic
polynomial of `xⁿ`. All `n`-th roots of unity in this field already lie
in the base field because it contains a primitive `n`-th root. Hence
`t` differs from `x` by a scalar root of unity. Conversely every such
translate has the same power.

For density, intersect an open neighbourhood of a regular elliptic element
with the open regular elliptic locus. `EllipticStar.exists_regular_power`
gives `y` there with `yⁿ` regular semisimple. Since this power centralizes
`y`, it is itself regular elliptic by
`isRegularElliptic_of_regular_mem_centralizer`. Together these facts
permit the use of elliptic trace separation on the linear factors.

For the given standard upper parabolic take the two normalized Jacquet
modules. The full-group lift includes irreducibility on the cover, so
`kpNormalizedJacquet_hasFiniteLength_of_isIrreducible` gives the finite
length needed for detection. The first hypothesis supplies the comparison
for this pair of modules. Applying `kpLeviTensorFromCharacters` with the
third hypothesis and the elliptic geometry gives vanishing when the linear
module is zero. For a supplied decomposition into irreducible essentially
square-integrable linear factors, it gives nonvanishing exactly when every
factor's scalar character kills the `n`-th roots of unity, and identifies
the given block lifts with those factors up to equivalence in the tensor
case. This argument uses no decomposition of the covered Jacquet module
for the first two conclusions.
