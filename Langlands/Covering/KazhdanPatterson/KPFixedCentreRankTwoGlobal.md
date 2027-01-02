# The competitor bound at a single pair of places

Fix the number field cover, quotient measure, full central character
$\Omega$, cuspidal source and completion identifications of the
fixed-centre problem. Work with a complete orthogonal family $\mathcal B$
of irreducible subrepresentations spanning the discrete part after closure.

## Rigidity at the third place

`HasFiniteRayRigidity` at $w$ asks for `HasKPEllipticRayRigidity` in each
splitting of the twisted local cover with the finite-place coefficient
character. Its consequence `no_opposite` rules out `HasOppositeFailure`
when the quotient measure is finite and the source has an essentially
square-integrable witness at $w$.

Indeed, take the subspace $Y$ missing $w$ alone in that obstruction.
Its isotypic character at $w$ is a positive rational multiple of the
fixed target character on elliptic power tests. In the splitting of
that comparison choose a local model of $Y$ by
`exists_fixedCentreComponent`. It is irreducible, admissible and genuine
and carries the restriction of $\Omega$. The ordinary target component
is essentially square-integrable by equivalence to the auxiliary witness.
The isotypic trace formula gives the positive ray for the chosen model.
Rigidity makes this model lift to the ordinary target, so $Y$ is elliptic
at $w$, contradicting the required nonellipticity. This deduction needs
only the positive part of the obstruction.

## Global equivalence

`uniqueFiniteLift_iff_bound_of_rigidity` assumes positive $r$ in rank
$r+1$, a nonzero finite invariant quotient measure, split-centre triviality,
sphericity at infinity, central and completion compatibilities and three
distinct discrete series places $a,b,w$ with a supercuspidal witness at
$a$. Assume finite character lifts, switching transfer and rigidity at
$w$. Then `HasUniqueFiniteLift` for $a,b$ is equivalent to
`HasAtMostOneCompetitor` for $a,b$ in $\mathcal B$. This follows by
removing the obstruction from `uniqueFiniteLift_iff_no_opposite`.
The bound counts members of $\mathcal B$ in the fixed sector lifting
cofinitely and elliptic at $a,b$. The conclusion supplies a lift
everywhere and compares it with all eligible discrete subspaces.

In rank two with determinant twist zero, `uniqueFiniteLift_iff_bound_rankTwo`
assumes `KPMetaplecticCorrespondenceStatement` and irreducible metic
witnesses at every finite place in addition to the field, source,
measure, character, auxiliary and family data. The local correspondence
supplies `HasFiniteRayRigidity.rankTwo` by the finite-place Steinberg
defect formula and the inverse Hilbert pairing. It supplies finite
character lifts through `kpIrreducibleMeticLocalComponentLift_of_correspondence`.
`HasSwitchingTransfer.rankTwo` gives the remaining transfer input.
Thus the same equivalence holds with these hypotheses. The discrete
local correspondence and the competitor bound remain to be established
for an unconditional application.
