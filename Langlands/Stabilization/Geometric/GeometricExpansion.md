# Geometric expansions and the coefficient criteria

`GeometricExpansionStatement` formulates the summation and coefficient
comparison in Arthur, *A stable trace formula I. General expansions*,
§7, equations (7.5) and (7.6) and Lemma 7.2, pp. 95–97.
It uses the coefficient families of (7.1)–(7.4), with the invariant
expansion given and stable coefficients on the proper auxiliary groups
already restricted to their stable bases. The latter represent the
smaller-group input to the expansion.

For either range, `FormSupport` requires local finiteness of the invariant
input, discreteness of the smaller coefficients and bounded preimages for
the proper transfers. The three forms are linear and their basis expansions
have finite support on each test. For matching tests the endoscopic form
is the sum of the weighted smaller stable expansions plus the residual
when the group is quasi-split. The expansion of this residual runs over
the full extended endoscopic basis. No stability of the residual is
assumed.

`Covers` allows any two index sets containing the relevant coefficients.
In the elliptic range `EllipticInputs` suffices to use the actual extended
sets `ΓEell` and `ΔEell`. In the orbital range one can always use the full
bases. Restricting this statement to smaller induced sets requires the
corresponding support bounds.

`CoefficientsAgree` and `OffStableZero` concern all allowed parts, which
means every part for orbital tests and the admissible parts for elliptic
tests. They imply `FormsAgree` and, in the quasi-split case,
`ResidualStable`, with Weyl constancy required in the elliptic range.
The converse criteria use Weyl constancy and `LocalVariation` on the
specified range. The stability converse also requires `StableSpan`.
These local conditions are explicit hypotheses. In particular the elliptic
criterion for `EllipticComparison` does not assert the availability of
admissible test variation for every set of places.
