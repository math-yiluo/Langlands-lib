# Rational unipotent labels and elliptic finiteness

`GlobalKGroup.rationalUnipotentLabels V` retains the global component and
the full conjugacy class at $V$ of a rational unipotent element. This is
the indexing by rational unipotent elements modulo conjugacy at the
specified places in J. Arthur, *A measure on the unipotent variety*,
Theorem 8.1 (p. 1269, with the number field discussion on p. 1273),
applied component by component. We compare it to the projected elliptic
indices of *A stable trace formula I. General expansions*, §2, (2.6)–(2.8).

`DistributionBasis.exists_rational_unipotent` starts with a rational
elliptic representative $x$ with semisimple part $s$. By `unipotentOrbit`
its localization is a central translate by $z$ of a conjugate of a
unipotent tuple. This gives the embedded $z$ as a local semisimple part.
By `JordanLocalizationStatement` the localization of $s$ therefore equals
that tuple of central elements. Translation by $z^{-1}$ shows that the
rational unipotent $s^{-1}x$ still represents the given orbital class.

For `finite_elliptic_unipotent_of_labels`, choose one tuple in each full
local conjugacy class. `GlobalCentralTorus.heightCorrection` multiplies a
conjugator by a central element so that the resulting conjugator lies in
the height domain. Thus the orbit of the chosen tuple recovers the same
orbital class. If the set of tagged rational labels is finite, the
elliptic unipotent indices lie in the orbital image of a finite set.
The argument requires no list of representatives for local classes
without a rational point.

`UnipotentRawExpansion.RationalIndexing` specifies bijections from the
original label types in the raw sums to these sets for the ambient group
and its proper Levis. The bijections are additional indexing data. With
these data and Jordan localization, `RationalIndexing.finite` obtains
both finiteness assertions in `CoefficientCase.PlaceLevel.finite` from
the finite indexing of the sums. The argument uses no identities between
the coefficients.
