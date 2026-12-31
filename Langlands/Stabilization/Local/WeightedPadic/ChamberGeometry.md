# From apartment geometry to a chamber system

Fix a source Levi \(M\) of \(X\), a `ChamberFrame` \(D\) in a real
apartment \(B\), and a split torus \(S\) with maps \(i,t\) to the two
groups. `ChamberGeometry` records the input for constructing the
compact subgroup and proving positivity in `ChamberSystem`.

* Both torus maps are maximal split. The linear map \(f\) from \(B\)
to the real cocharacter space realizes the root set by `ApartmentRootImage`
and the height pairing by evaluation of fixed characters restricted to \(S\).
* The scheme parabolics have the base, distinctness, coverage, regular
central directions and contraction properties of `ChamberSystem`.
For each chamber its cocharacter realizes its positive roots, and the
rational radical points lie in the corresponding dynamic unipotent group.
* Each adjacency along \(v\) admits a `ChamberWall`. Its cocharacter
\(\zeta\) realizes the intersection of the two positive root sets.
Its centralizer \(H\) contains \(M\) as the centralizer in \(H\) of the
first chamber's cocharacter \(\xi\), compatibly with both Levi and torus
inclusions. An automorphism of \(S\) fixing \(\xi\) is compatible with an
automorphism of \(H\) and with the twist of \(M\) up to an inner
correction. Trivial height of the image in \(H\) implies that the
\(D\)-height in \(M\) belongs to the real line spanned by \(v\).

## The sign of the height

`ChamberGeometry.positive` assumes semistandard compact properties for
\(K\) and its preimage in \(H\). Given \(u m w\in K\) with the two
radical factors, `ApartmentRootImage.signs` and `SemistandardCompact.wall`
give trivial height of the image of \(m\) in \(H\). They also yield a
character \(\chi\) of \(M\) of nonpositive height on \(m\), restricting
to the sum of negative Lie weights in \(H\). By `WallDeterminant.fixed`,
\(\chi\) is fixed by the twist of \(M\). Its pairing with \(v\) is
strictly negative by `ApartmentRootImage.eval_neg`. Writing the height
as \(c v\) by the line condition gives
\(c\langle\chi,v\rangle\leq 0\), hence \(c\geq 0\).

## Assembly

`ChamberGeometry.system` takes a semistandard compact subgroup with
semistandard preimages in all cocharacter centralizers of the torus.
Each scheme parabolic gives coordinates with this compact and the
prescribed Levi inclusion. `SemistandardCompact.factor` supplies the
point factorization for these coordinates. Applying the sign argument
at each adjacency supplies the last field of `ChamberSystem`.
`ChamberGeometry.nonempty_system` obtains such a compact subgroup by
`semistandardCompact`.
