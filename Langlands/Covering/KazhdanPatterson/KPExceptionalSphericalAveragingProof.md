# Proof of Kazhdan–Patterson Theorem I.4.3

`kpExceptionalSphericalAveraging` proves
`KPExceptionalSphericalAveragingStatement`. The proof writes the positive
rank as `m + 1` to apply the longest intertwiner results. The tame Hilbert
symbol lemmas give triviality on pairs of units and detection of orders
modulo \(n\) by pairing with units. These supply the hypotheses for
`sphericalAveraging_canonical`.

`kpUnramifiedPrincipalSeries` provides canonical tame inducing data with
the prescribed central character. The Weyl-twisted central characters also
agree, so `nonempty_principalSeries_iso` identifies the target principal
series. For the canonical datum, `kpExceptionalImage` supplies a longest
intertwiner for the coordinate Haar measure and identifies its image as
the irreducible socle. The original intertwiner image is irreducible by the
same theorem. Its inclusion into the original target followed by the
target isomorphism embeds it into the canonical target.
`IsIrreducibleSocle.nonempty_equiv_of_subrepresentation` identifies that
image with the canonical image.

The resulting equivariant linear equivalence carries the original
spherical vector to a spherical vector in the canonical image. Compose
the given functional with the inverse equivalence to obtain the functional
there. The two scalar integrands agree at each element of the lifted
integral unipotent subgroup, and the factors in the formula agree by
equality of the Weyl-twisted central characters. The canonical formula
therefore gives the asserted equality for the original datum and its
intertwining integral.

The source is D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), Theorem I.4.3, printed p. 87, and its proof
on pp. 88–89. The comparison uses the central-character independence of
the principal series on p. 58, the canonical inducing data on pp. 59–60,
and the unique irreducible subrepresentation in Theorem I.2.9(a), p. 72.
Literature ID `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
