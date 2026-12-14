# Root ratios of the unramified linear component

Let $F$ be a p-adic field and $z$ an ordered tuple of nonzero complex
numbers. If the entire normalized series `principalSeriesOfTuple F z` is
irreducible, no two of its inducing characters differ by a twist by the
residue-normalized absolute value. `kpTransportCharacter` pulls each
unramified character back through the inverse of an isomorphism to a
second local field. For a homeomorphic isomorphism,
`kpTransportCharacter_ratios` excludes both the absolute value and its
inverse as ratios of the transported characters.

## Argument

Use the singleton cuspidal data of the rank-one unramified characters.
Their product of segment socles is equivalent to the given series by
`ofCuspidalsInducedIso` and `unitaryBlockEquiv`. These equivalences are
available for arbitrary uniformizer values. The segment socle product
irreducibility criterion therefore says that no two singleton segments
in the product are linked.

If one character were the absolute-value twist of another, the identity
map on their character lines would identify the former rank-one object
with the determinant twist of the latter. The corresponding cuspidal
data would be $\rho$ and $\rho(1)$. Their singleton segments have
integral coordinates $[0,0]$ and $[1,1]$ on the same twist line.
Integral twist freeness and the interval criterion for precedence imply
linkage, giving a contradiction. This proves `principalSeries_ne_norm_twist`.

The residue-normalized absolute value is preserved by the field
isomorphism. Pulling a proposed ratio equality back to $F$ thus contradicts
the preceding result. Interchanging the indices excludes the inverse.

Finally `KPSphericalCuspidalFamily.exists_regular_principalSeries`
applies this to the ordered component of `exists_principalSeries`.
The comparison of the canonical topology with the completion topology
allows the continuity hypotheses in the KP statement to be used directly.
Repeated tuple entries are allowed. The conclusion concerns the linear
inducing characters and supplies the exclusions needed for matching root
characters on the cover.
