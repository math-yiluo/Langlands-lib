# Selected-place continuation for flat star averages

`KPStarSelectedPlaceContinuationStatement` concerns an admissible Eisenstein
section of real exponent \(l\) and its average against a compatible star
character on a factorizable torus, using an invariant probability measure
on the compact star quotient. For each section, Weyl element \(w\), and pair
of lifts of the inverse Weyl representative and the evaluation point, the
condition allows a finite seed of places. It applies to every finite set
containing that seed whose complement is tame, where the lifts belong to the
lifted levels and the averaged section has a factorization with normalized
spherical vectors.

The integral uses the \(w^{-1}\)-inversion coordinates, restricted to entries
integral at the finite places outside the selected set. For each valid
archimedean character presentation, multiply this integral by the reciprocal
local \(L\)-factors at the selected finite places and all infinite places,
over the positive roots \((i,j)\) inverted by \(w\), at
\(z_{ij}=n(\nu_i-\nu_j)\). The resulting function on the part of the dominant
chamber where all \(\Re z_{ij}\) for the inverted roots exceed a common bound
must agree there with a holomorphic value on the strip
\(n(l_i+\Re\nu_i-l_j-\Re\nu_j)>-1\) for every \(i<j\).

`kpNormalizedFlatStarIntertwining_of_selectedPlaces` assumes this condition,
an additive adelic Haar measure of covolume one, a faithful coefficient
character, and rank at least two. The proof lifts the inverse Weyl
representative and the evaluation point to the restricted product.
`kpSectionAverageEulerFactorization` supplies
the selected set and the partial quotients. The power-coroot comparison
identifies the Hecke characters in these quotients with the root characters of
the inducing datum, whose absolute exponents are \(n(l_i-l_j)\).

Absolute integrability from `kpSectionAverageFlatIntertwining` gives
holomorphy of the height-normalized standard integral on the dominant
chamber. The output height is entire, so multiplying it back gives
holomorphy of the ordinary integral. The completed-factor comparison in
`kpNormalizedFlatContinuation_of_selectedPlaces` gives a holomorphic
normalized value on the same strip. At every dominant point where the
completed factors in the identity are analytic, the full standard integral
times the product of \(\Lambda_{ij}(1+z_{ij})\) equals the normalized value
times the product of \(\Lambda'_{ij}(1-z_{ij})\). Both products range over
the roots inverted by \(w\), and the primed factors are for the inverse
root Hecke characters.

This implication formalizes the factorization and comparison in Kazhdan and
Patterson, *Metaplectic forms*, §II.1, pp. 109–112.
