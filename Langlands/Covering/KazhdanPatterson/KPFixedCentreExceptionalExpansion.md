# The trace expansion forced by failure of the fixed-centre lift

Fix a complete orthogonal family $\mathcal B$ of irreducible subspaces of
the discrete part. Let $a,b,w$ be distinct finite places. In the notation
of `HasSingleRayException`, write $J_b,J_w$ for members with just the
indicated exception, nonelliptic there and with trace proportional to the
fixed-centre target on elliptic powers.

`HasExceptionalExpansion` requires such a pair in $\mathcal B$ and a
finite set $Y$ containing $b,w$ and omitting $a$. For one system of local
splittings and Haar measures write $\phi_v(J)$ for the isotypic character.
For all elliptic power tests $g$ at $b$ and $f$ at $w$, require

$$
 \phi_b(J_w)(g)\,\phi_w(J_b)(f)
   = \sum_{J\in B} c_J\,\phi_b(J)(g)\,\phi_w(J)(f).
$$

Both factors on the left must be detectable. They use the **matching**
places of the single exceptions. On the right, $B$ consists of members of
$\mathcal B$ which are weak lifts in the fixed sector, match outside $Y$,
are nonelliptic at both $b,w$ and have elliptic star values at both.
The pairs of isotypic characters in $B$ are distinct. The coefficients are
fixed for all tests, and for each test pair only finitely many products
on the right are nonzero. Further failures of matching inside $Y$ are
allowed. The formula uses the isotypic characters of the members themselves.

## Equivalence under spectral hypotheses

`uniqueFiniteLift_iff_no_expansion` uses the fixed-centre data, compatible
characters and completion maps, a nonzero finite invariant measure,
spherical cuspidal source trivial on the split centre, irreducible metic
witnesses, finite local lifts, and matched powers at infinity. Assume
discrete series at $a,b,w$ with supercuspidal source at $a$. In the one
family assume `HasAtMostOneCompetitor` for $(a,b)$ and $(a,w)$, and
`HasFiniteDoubleTypes` for $a,b,w$. Then existence and uniqueness in
`HasUniqueFiniteLift` for $(a,b)$ are equivalent to the absence of the
above expansion.

* `HasUniqueFiniteLift.no_expansion` uses just the single exception at
  $w$. It matches at $a,b$, hence is elliptic at both and would have to
  equal the full lift.
* Conversely suppose existence and uniqueness fail. Obtain the two
  single exceptions from `singles_of_finite`. Restrict the family to a
  sector expansion and use `eventually_orbitalProducts_of_powers` to
  choose $Y$. A full sector member would give uniqueness. The two
  `matches_of_single` implications now allow `HasOrbitalProducts.double_span`
  to give the sampled span on the doubly nonelliptic members. At the
  respective matching places, `globalLift_iff_target_isotypic` and
  `kpIsotypicCharacter_eq` identify the traces of $J_w,J_b$ with the two
  targets. Each target admits a detecting elliptic power test. Apply
  `HasKPCrossExpansion.of_span` with the two orders of per-test finiteness
  to get the fixed coefficients.

This equivalence neither establishes the spectral hypotheses nor rules
out the expansion unconditionally.
