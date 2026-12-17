# Transport of the geometric centre sequence

`centreEquivariance` proves `CentreEquivarianceStatement`. The proof
derives the compatibility in the component calculation of Ngô, §3.9,
from the cyclic pairing and its behavior under a change of generator.

`diagonalComponents_baseChange` identifies `mapDiagonalComponents` on
the spectra themselves. Let \(K,K'\) be algebraically closed and \(M\) be
finitely generated. For \(F:K\to K'\), \(b:N\to M\) and a prime of
\(K'[M]\), contract the prime to \(K[M]\) and to \(K'[N]\). The component
of the second contraction is obtained from the component of the first by
pullback along \(b\) and applying \(F\) to values. Indeed each component
over \(K'\) contains a point arising from a character over \(K\).
To see this, take a \(K'\)-point on the component and restrict its
character to torsion. Its values are roots of unity, so they belong to
the image of \(F\) by splitting of \(X^n-1\) over \(K\). Injectivity of
\(F\) gives a character on torsion over \(K\), which extends to \(M\)
by `diagonalComponentProjection_surjective`. For this representative
both contractions are calculated by evaluation. Continuity of the two
maps on spectra gives the same conclusion for the original prime.

`existsUnique_centreTorsion` takes the inverse of the isomorphism
in `cyclicCentreImage`. For uniqueness, `torsion_unique` lifts both
arguments of the inverse pairing to lattice representatives, where the
normalization prescribes its value. Substituting this isomorphism into
the kernel computation in `cyclicCentreImage` gives `centreTorsion_ker`.
It identifies the kernel of projection onto the auxiliary image with
the image of `centreToCoinvariants`. In tame coordinates,
`tameFixed_class` gives the formula on constant fixed points. Conversely,
choose the normalized tame quotient and compare with the normalized
torsion isomorphism on those points. Surjectivity of
`diagonalComponentProjection` gives equality on every component.

The character map \(b\) sends a relation \((s'-1)x\) to
\((s^a-1)b(x)\), which vanishes in the source coinvariants.
For the adjoint map \(d\), `cocharacter_map` uses the two tests in
`cocharacter_zero_iff`. The first tests pairings with cyclic sums,
which `cyclic_transport` carries through \(b\). The second tests the
weighted pairing on the kernel of the cyclic sum. Here `weight_map`
combines adjointness with the weighted part of `cyclic_transport` to
show that evaluation using \(F(\zeta)^a\) gives the image under \(F\)
of the original evaluation. Coprimality makes this a primitive root
of the required order.

`torsion_square` applies the same evaluation identity to representatives
of torsion classes on both sides. Since \(b(Q')\subseteq Q\), the
induced map on the quotients by the root lattices commutes with
restriction to the centre. Evaluating on torsion gives `fixed_square`.
Composing the two squares shows that the induced map on cocharacter
coinvariants preserves the centre image. By `centreTorsion_ker` it
therefore descends through the projection to the auxiliary image.
Evaluating on lattice representatives gives the formula for the other
projection. Finally `dual_square` uses `restrictMap_comp` to dualize
both projection squares over each commutative base ring.
