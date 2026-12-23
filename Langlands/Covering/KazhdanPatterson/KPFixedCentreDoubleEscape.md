# Two nonelliptic components and varying local characters

Fix a complete orthogonal family $\mathcal B$ of irreducible subspaces of
the discrete part, a prescribed central character and an ordinary source.
Take three distinct auxiliary discrete series places $a,b,w$, with a
supercuspidal source at $a$. Suppose that for each of the pairs $(a,b)$
and $(a,w)$ there is at most one weak lift in the family elliptic at both
places of the pair. Here ellipticity requires an ordinary essentially
square-integrable witness. Assume finite local character lifts and the
hypotheses of `eventually_orbitalProducts_of_powers`, including matched
source powers, a nonzero finite invariant quotient measure, compatible
characters, irreducible metic components and the spherical condition at
infinity.

`HasAtMostOneCompetitor.double_escape` gives the following consequence of
failure of `HasUniqueFiniteLift` for $a,b$.

* Some member of $\mathcal B$ is nonelliptic at both $b,w$, misses exactly
  $b,w$ and has star values at both places, or
* `HasDoubleEscape` holds. For some local splittings and Haar measures,
  there is a sequence of weak lifts in $\mathcal B$ matching at $a$ and
  nonelliptic at both $b,w$. One fixed nonempty finite set $D$ records
  **all** failures of lifting outside $b,w$ and **exactly** those of $b,w$
  that have no star value. It omits $a$ and at least one of $b,w$. At
  every place of $D$ the isotypic characters are pairwise distinct along
  the sequence.

This consequence uses no switching transfer. It gives neither an exclusion
of these configurations nor an assertion that they suffice for failure.

## Derivation

Take the sector expansion inside $\mathcal B$, and choose a finite set
large enough to include $b,w$ and give orbital comparisons after erasing
$a$. `HasOrbitalProducts.double_test` applies with the two bounds restricted
to the sector. A full member would yield uniqueness by
`HasAtMostOneCompetitor.uniqueFiniteLift`.

For the remaining case, define a predicate on places to mean that a star
value exists at the two distinguished test places and that lifting holds
at the others, using only the condition for the place in question. Every
finite list gives a member satisfying this predicate wherever its type is
listed, by the three alternatives for a double test witness. Apply
`HasKPTypeSequence.of_lists`, omitting $a$ where lifting already holds.
The predicate is constant along the resulting sequence at each place.
Its failure set $D$ lies inside the chosen finite set with $a$ erased.
If $D$ is empty, the first term lifts outside $b,w$ and has both star
values. Lifting at either place would imply ellipticity by the auxiliary
discrete series hypothesis. If $D$ is nonempty, the local models at each
place of $D$ are pairwise inequivalent. Character separation and the
isotypic character identity give injectivity there.
