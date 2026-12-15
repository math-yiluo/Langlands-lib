# Tame factorization of the star sign in arbitrary rank

`kpTameFactorStarSign` proves `KPTameFactorStarSign F r n`. For a characteristic-zero nonarchimedean local field $F$, positive even degree $n$ prime to the residue characteristic $p$, and any rank $r$, the identity `KPFactorStarSign F r n` holds. In the field coordinates of that statement, the sign of the original matrix is the product of `kpFactorSign` on the coordinates. This factor equals one when the characteristic polynomial of the torsion part splits and equals the coordinate star sign otherwise.

The proof uses the common exponent construction of `KPSmallFactorStarSign` in arbitrary positive coordinate dimensions. Since the valuations extend the base valuation, the residue characteristics agree. Take the product $m$ of prime-to-$p$ exponents of the torsion parts of the $n$th powers. The torsion parts are scalar, and a diagonal entry shows that each scalar has $m$th power one. The Jordan limit `IsTopologicalJordanDecomposition.tendsto_part` therefore gives convergence of the powers with exponents
$$
 n p^{\varphi(m)j}
$$
to those same scalars. The exponents are positive and even, and $2$ is a valuation unit since $n$ is even and prime to $p$. Apply `BlockStar.torsionCoordinateSign`. Regularity passes to the coordinate powers, so `kpSplitTorsionStarSign` removes exactly the split contributions.

`kpUnitHeckeUnrestricted_of_nonsplit` substitutes this result into `kpTameUnitReduction`. It proves the unrestricted unit statement **conditional on** `KPTameNonsplitUnit` for every field and tame degree with the specified primitive roots.
