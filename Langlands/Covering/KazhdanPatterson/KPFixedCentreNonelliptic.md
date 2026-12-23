# Nonelliptic obstructions in a discrete decomposition

Fix an orthogonal family $\mathcal B$ of irreducible invariant subspaces
spanning the discrete part of the automorphic quotient. Fix a source,
a central character $\Omega$, and discrete series places $a,b$ with
$b\ne a$. Assume the supercuspidal condition at $a$ and the hypotheses
of `eventually_orbitalProducts_of_powers`, including matched source powers,
spherical behaviour at infinity, the irreducible metic condition, the
central character conditions and a finite nonzero quotient measure.
Assume finite-place character lifts in the prescribed centre.

`HasAtMostOneCompetitor.nonelliptic` also assumes that at most one member
of $\mathcal B$ is a weak lift elliptic at both $a,b$. If existence and
uniqueness in `HasUniqueFiniteLift` fail as a joint conclusion, then
`HasNonellipticAlternative` holds for **each** auxiliary discrete series
place $w\ne a$. This includes $w=b$. No switching transfer hypothesis
enters this deduction.

## Meaning of the alternative

For some local splittings, Haar measures and fixed-centre target at $w$,
one of the following holds. All traces of members of $\mathcal B$ are
isotypic characters of the indicated subspaces.

1. $w\ne b$. A member with exact exception $\{w\}$ is elliptic at $b$
   and nonelliptic at $w$. Its trace on elliptic power tests at $w$ is a
   nonzero multiple of the nonzero restricted target trace.
2. A test supported on elliptic powers at $w$ detects the target and
   every member of a sequence in $\mathcal B$. These are weak lifts
   matching at $a$, with a nonzero elliptic star value at $w$. They are
   nonelliptic at $b$ and fail to lift there. The mismatches form one
   fixed subset of a finite set omitting $a$. At each mismatch other
   than $w$ the isotypic characters are pairwise distinct.

For $w\ne b$, the second case in particular gives infinitely many
characters at $b$. For $w=b$ only the second case is possible and the
sequence can be constant if the only mismatch is $b$. Nonellipticity
means absence of an elliptic component in the sense requiring an
essentially square-integrable ordinary witness.

## Argument

`exists_sectorExpansion_subset` retains just genuine discrete members
with the prescribed central action. The support lemmas for the discrete
trace weight show that this restriction preserves the trace expansion
for operators with range in the corresponding sector, as in
`IsKPDiscreteFamily.exists_sectorExpansion`. The competitor bound passes
to a subfamily by `mono`. If a full member occurs, the bound gives
`HasLiftIsolation` since matching at either auxiliary place implies
ellipticity there. `HasLiftIsolation.uniqueFiniteLift` then gives
uniqueness among all competing subspaces, including those outside
$\mathcal B$.

Choose local models and apply `HasSectorOrbitalProducts.ray_or_sequence`.
In the proportional case the member must miss $w$, since otherwise it
would be full. If elliptic there, it could be annihilated by an elliptic
power test detecting the target, by `HasFiniteEllipticTypes.avoiding`
applied to the singleton. This contradicts proportionality, proving
`lift_of_elliptic_ray` and giving the first case. In the sequence case,
nonellipticity at $b$ implies a mismatch there. Replace traces of local
models by isotypic characters using `kpIsotypicCharacter_eq`. Equality
of characters of two local models would imply equivalence by character
separation, giving the required distinctness.
