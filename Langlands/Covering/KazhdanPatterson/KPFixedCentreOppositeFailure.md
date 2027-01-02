# Opposite character multiples at the third auxiliary place

Fix a complete orthogonal family $\mathcal B$ of irreducible subspaces
of the discrete spectrum, a cuspidal source and the compatible central
character $\Omega$. The following criterion concerns uniqueness among
weak lifts elliptic at **one** pair $a,b$. The third auxiliary place $w$
provides the test for existence.

## The obstruction

`HasOppositeFailure` requires two members $Y,X$ of $\mathcal B$ in the
prescribed sector with exact failures $\{w\}$ and $\{b\}$ respectively.
Each failed component has a nonzero elliptic star value and admits no
lift to an essentially square-integrable ordinary representation.
For some fixed-centre target at $w$, write $q$ for its distribution
character and $\psi_Z$ for the isotypic character of $Z$ there. With the
same local splitting and Haar measure, the following identities must hold
on tests supported in the elliptic power locus.

* $q$ is detected there and $\psi_Y=cq$ for a positive rational $c$.
* A sum of characters $\psi_Z$ equals $-m q$ for a positive integer $m$.
  Each $Z$ belongs to $\mathcal B$, has exact failures $\{b,w\}$,
  shares a local model at $b$ with $X$ and is nonelliptic at $b$.
  The sum allows repetitions and has finite support on each test,
  including tests with unrestricted support.

The condition leaves ellipticity of these double failures at $w$ open.

## From the trace identities

`HasPositivePairedCancellation.opposite` uses a finite quotient measure,
unitary centre, finite character lifts, three distinct discrete series
places and the bound `HasAtMostOneCompetitor` at $a,b$.
All single failures at $w$ match at $a,b$ and are therefore elliptic
there. The bound identifies their subspaces even if the index set counts
copies. Apply `isotypic_integral_span` at $b$ and
`HasKPPositivePairedTrace.single_ray` to obtain the positive rational
multiple at $w$. A member missing $b$ alone gives the reference at $w$.
Identify this reference with the target character by local isotypy.
If $Y$ were elliptic at $w$, `lift_of_elliptic_ray` would force the
missing lift.

On the detecting tests choose a single failure $X$ at $b$ whose trace
ratio there has positive real part. In particular its trace is nonzero. Reverse the two mixed identities and apply
`HasKPPairedTrace.integral_in_class` with the character of $X$ at $b$.
Separation follows from irreducible admissible realizations of the
nonzero isotypic characters. Equality with this nonzero character gives
a common local model by `shareLocalType_of_character_eq`. Detection at
each failure supplies the required star values. Any member used in this
sum, and $X$ itself, would coincide with $Y$ if elliptic at $b$, since
each matches at $a$. This contradicts failure at $b$.

## Criterion

`uniqueFiniteLift_iff_no_opposite` assumes the positive rank parameter,
split-centre triviality, sphericity at infinity, the central and completion
compatibilities, finite character lifts, a nonzero finite invariant quotient
measure and three distinct auxiliary discrete series places with a
supercuspidal witness at $a$. Assume switching transfer for $a,b,w$.
Then `HasUniqueFiniteLift` for $a,b$ is equivalent to the competitor bound
for $a,b$ in $\mathcal B$ together with the absence of `HasOppositeFailure`.

Uniqueness implies the bound and rules out $Y$ since it matches at $a,b$.
Conversely `kpTraceArchPowers` supplies matched powers, so
`lift_or_positivePairedCancellation` gives a full member or positive
paired cancellation. The previous argument excludes cancellation under
the two conditions. The bound applied with the full member gives uniqueness
among all eligible subspaces by `HasAtMostOneCompetitor.uniqueFiniteLift`.
The criterion does not prove the bound or exclude the obstruction.
