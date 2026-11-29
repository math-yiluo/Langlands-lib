# Transfer of splittings through determinant twists

For a homomorphism \(f:\mathrm{GL}_r(F)\to\mathrm{SL}_m(F)\), suppose a
subgroup of the special linear group has a homomorphic lift. On a
subgroup of the general linear group mapping into it, the coefficient
coordinate of the composed lift supplies the lift whenever the
cocycles agree on that subgroup. This transfer gives
`determinantTwistedPullbackSplitting` when the determinant pairing is
trivial there. For the integral subgroup, the
determinant is an integral unit, so the tame unit–unit identity is
sufficient for `integralTwistedPullbackSplitting`.

Over a complete nontrivially normed field, take the inverse image of the
open split subgroup under a continuous \(f\) and intersect it with the
inverse image of the subgroup of \(e\)-th powers under determinant. The
power subgroup is open since its range is an identity neighborhood.
If the coefficients are killed by \(e\), bilinearity kills the determinant
pairing on this intersection. `localTwistedPullbackSplitData` uses its
homomorphic lift to construct the topology through the local
conjugation argument. This uses that \(e\) is nonzero in the field.

The direct determinant embedding is the single-coordinate padding with
exponent \(-1\), so it is continuous and sends integral matrices to
integral matrices. The definitions `kpLocalSplitData` and
`kpIntegralSplitting` apply the transfer to this embedding with the
twist exponent \(c+1\).

Kazhdan and Patterson, *Metaplectic forms*, §0.1, Proposition 0.1.2 and
its continuation, printed pp. 42–43 (PDF pp. 9–10), shrink the split
subgroup so the determinant symbol is trivial and use the whole
integral group in the tame case. Here the special-linear splitting and,
for the integral specialization, the unit–unit identity are inputs.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
