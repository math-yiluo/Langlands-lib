# Compact products on a common wall

`SemistandardCompact.wall` gives two height tests for the middle factor in
the product used by `ChamberSystem.positive`. Let \(i:S\to G\) be a map
from a split torus to a connected reductive group over a nonarchimedean
local field. Consider cocharacters \(\xi,\psi,\zeta\) of \(S\), with
\(H=Z_G(\zeta)\) and \(M=Z_H(\xi)\) represented by \(j:H\to G\) and
\(l:M\to H\). Write \(t:S\to M\) and \(s:S\to H\) for the factorizations
of \(i\). Assume the compact subgroup \(K\) and its preimage in \(H\)
have the `SemistandardCompact` properties for \(i\) and \(s\).

`WallRootSigns i ξ ψ ζ` collects two sufficient conditions on the relative
roots of \(i\). They encode containment in the parabolic of the common
face and opposition inside its Levi.

* A root nonnegative on either \(\xi\) or \(\psi\) is nonnegative on \(\zeta\).
* A root vanishing on \(\zeta\) and positive on \(\psi\) is negative on \(\xi\).

For \(u\in U_G(\xi)\), \(w\in U_G(\psi)\) and \(m\in M(F)\), suppose
\(u\,j(l(m))\,w\in K\). Then \(l(m)\) has zero logarithmic height in
\(H\), written `1` in the multiplicative wrapper of `localHeight`.
There is also a rational character of \(M\) restricting along \(t\)
to `positiveWeightCharacter s (-ξ)` whose height on \(m\) is nonpositive.

The first sign condition puts both radicals in the parabolic for \(\zeta\)
by `RelativeRoot.unipotent_le_parabolic_of_nonnegative_rootSupport`.
The common torus intersection product
`Dynamic.unipotent_inf_parabolic_eq_mul` factors each radical point
into a point in the centralizer and a point contracting under \(\zeta\).
The former lies in the original radical, so it lifts to the corresponding
radical of \(H\) by closed subgroup functoriality. Taking the cocharacter
limit of the product gives \(j(x\,l(m)\,y)\) for these lifted points \(x,y\).
`SemistandardCompact.limit_mem` keeps this limit in \(K\) by factoring
the initial point as its limit times a contracting point and applying `split`.

Every character of \(H\) takes value one on either lifted radical by
`Dynamic.comp_eq_comp_of_hasLimit_to_commutative`. The compact subgroup
of \(H\) lies in the common norm kernel, so the height of \(l(m)\) vanishes.
Finally each relative root in \(H\) is an ambient root vanishing on
\(\zeta\). The second sign condition and `Dynamic.unipotent_le_of_positive_rootSigns`
put \(y\) in \(U_H(-\xi)\). The opposite determinant estimate
`HasChamberLieLattice.exists_wallCharacter` applies in \(H\).
