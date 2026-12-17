# Computing the Lie cokernel for the inclusion of the spectral order

`Langlands.Ngo.LinearSpringer.unitsLieColength_of_spectral` derives
`UnitsLieColengthStatement` from `SpectralOrderStatement` and
`SpectralNormalizationStatement`.

For a field $k$, let $O=k[[t]]$ and let $P\in O[x]$ be monic of positive
degree with separable generic polynomial. Write $B=O[x]/(P)$ and let
$f\colon B\to B^\flat$ be `orderToNormalization P hP`.

1. By `SpectralNormalizationStatement`, $B^\flat$ is finite free of rank
   $\deg P$ over $O$. Applying `Module.finBasisOfFinrankEq` gives a basis
   indexed by `Fin P.natDegree`.
2. Fix arbitrary bases of $B$ and $B^\flat$ indexed by `Fin n` and `Fin m`.
   The [normalization colength calculation](NormalizationColengthOfSpectral.md)
   gives finite length and $\ell_O(B^\flat/f(B))=\delta$ using the two
   spectral hypotheses.
3. For the chosen bases `b` and `b'`, apply
   [`FiniteFreeAlgebraUnits.lieCokernelEquiv`](../../GroupScheme/Lie/FiniteFreeAlgebraUnitsLie.md)
   to `b`, `b'` and $f$. The induced map on the Lie algebras of the unit
   group schemes corresponds to $f$ under the linear identifications of the
   Lie algebras with their underlying algebras. The equivalence therefore
   identifies the quotient by the range of `Lie.targetMapLinear` with
   `normalizationQuotient P hP`.
4. `LinearEquiv.length_eq` equates the two lengths in $\mathbb N\cup\{\infty\}$.
   Transitivity gives the asserted value $\delta$. `Module.length_ne_top_iff`
   carries the finite length assertion across the same equality.
