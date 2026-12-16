# Parity in the actual centralizer valuation quotient

`Langlands.BruhatTits.Cartan.ramifiedQuadraticTransversal` proves
[`RamifiedQuadraticTransversalStatement`](RamifiedQuadraticTransversalStatement.md).
The proof uses the actual character valuation of the centralizer \(Z\) and
its restriction to \(S=\mathbf G_m\). The hypotheses of connected reductivity
and maximal splitness describe the intended application. Once the centralizer
datum, roots and parametrization are given, the argument uses just those data
and affineness of the ambient group.

## Comparing the two valuations

In the namespace `QuadraticCentralizer`, `scalar` is the point map of \(s\)
written on \(F^\times\). The homomorphism `order` transports
`LocalField.normOrderUnits` to \(Z(F)\) by \(e^{-1}\). Write its integer value
as \(d\), so \(d(e(a))=\operatorname{ord}_F N_{E/F}(a)\).

`isCompact_ker_normOrderUnits` works for arbitrary finite extensions. By
`fieldOrderUnits_ker` and `TorusNormKernel.localNorm_eq_one_iff`, the kernel
on \(E^\times\) is exactly the set where \(\|N_{E/F}(a)\|=1\). The spectral
topology is the module topology by `FiniteExtension.spectralTopology_eq_moduleTopology`.
Thus `TorusNormKernel.isCompact_units_algebraNorm_eq_one` proves compactness,
using properness of the local field. Continuity of \(e\) gives a compact
subgroup of \(Z(F)\). By `compactSubgroup_le_rationalCommonNormKernel` and
`rationalCharacterValuation_ker`, every rational character valuation vanishes
on it. Applying this to the quotient of two units of equal norm order shows
that \(d\) determines the character valuation.

For the quadratic extension, the scalar norm is \(t^2\), so
\(d(s(t))=2\operatorname{ord}_F(t)\). Let \(\pi\) be the chosen uniformizer.
For \(n=d(z)\), the points \(z^2\) and \(s(\pi)^n\) have the same order
\(2n\) and hence the same character valuation. The comparison
`centralizerValuation_eq_of_characterValuation_eq` gives equality of their
real centralizer valuations. By `centralizerValuation_uniformizerSection`,
\(s(\pi)\) has valuation \(1\otimes\mathrm{id}\). Evaluating at the square
character \(\alpha_2\) gives
\[
  2\alpha_2(\operatorname{val}_Z(z))=2n.
\]
This proves `eval_two`. It also proves the converse in `valuation_eq_iff`,
since equality of character valuations forces equality after evaluating
\(\alpha_2\).

## Quotient and chamber

`latticeResidue_eq_one_iff` unpacks the kernel of the quotient map to
`rationalCharacterValuationImage C.Z ⧸ splitValuationImage C.s`. A point
whose valuation comes from a split point has even order by the scalar
formula. Conversely, if \(d(z)=2n\), the split point \(s(\pi^n)\) has the
same valuation. For \(f=e(w)\), the hypothesis gives \(d(f)=1\) by
`fieldOrderUnits_ord`, so its residue differs from that of the identity.
Every class has a point representative by `latticeResidue_surjective`.
If its order is odd, dividing by \(f\) gives even order. This proves the
bijection in `finiteTransversal`.

The identity cocharacter pairs with the roots by \(2\) and \(-2\). Thus
\(\alpha_2\) alone is positive and `eval_two` identifies dominance with
\(d\geq 0\). All cocharacters of \(\mathbf G_m\) are integral powers by
`Gm.powerHom_surjective`. Evaluating them at \(\pi\) gives precisely the
points \(s(\pi^n)\) for \(n\in\mathbb Z\). Their orders are \(2n\), so
the dominant ones have \(n\in\mathbb N\). Scalar compatibility expresses
these points in the requested extension coordinates.

Both representatives are dominant. Multiplying \(s(\pi^n)\) by one of them
gives order \(2n\) or \(2n+1\), each nonnegative exactly when \(n\geq 0\).
Using `C0Plus_eq_inter_dominant`, `chamberCompatible` applies this equivalence
to each product in both directions, proving the equality of the two sets
in Renard V.3.23. The [statement page](RamifiedQuadraticTransversalStatement.md)
gives the source and the origin of this rank-one criterion.
