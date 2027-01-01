# Fixed-centre lifts away from a prescribed auxiliary place

`KPTraceCoverData.IsLiftAway` means that a single genuine discrete subspace
with central action $\Omega$ is a weak lift of the specified source, matches
at every finite place other than $v$, and has a nonzero elliptic star value
at $v$ if matching fails there. The last condition uses
`HasEllipticStarComponent`. It does not assert a square-integrable lift
at the possible exception.

## Degree one

For covering degree one, `exists_liftAway_degreeOne` gives such a subspace
for either chosen value $v=b$ or $v=w$. The hypotheses are those of the
fixed-centre setting in `KPFixedCentreIrreducibleMeticGlobalLiftStatement`
with the cover packaged as `KPTraceCoverData`. The rank is $r+1$ with
$r>0$. The source is cuspidal, trivial on the split centre, spherical at
infinity and has irreducible metic witnesses at all finite places. Its
central character and the prescribed covered character satisfy the stated
compatibility relation. We use the supercuspidal witness at $a$ and the
two discrete series witnesses at $b,w$, with $a,b,w$ distinct. No separate
discrete series hypothesis at $a$ is needed. The quotient measure is
nonzero, finite and right invariant. The completion identifications are
bicontinuous and respect the embeddings of the number field.

Taking $v=w$ therefore gives a weak lift matching in particular at $a,b$.
Choosing $v=b$ may give a different subspace. This result alone proves
neither simultaneous matching everywhere nor uniqueness.

## Proof and general form

The argument is a consequence of `lift_or_positivePairedCancellation` and
`HasPositivePairedCancellation.five`. In arbitrary covering degree,
`exists_liftAway_mem` assumes finite character lifts and switching transfer
in place of the metic hypothesis. It works inside any pairwise orthogonal
family of irreducible subspaces spanning the discrete part after closure.
For any prescribed set $E$ with `HasFiniteEllipticTypes` at $v$, the
member obtained can belong to $E$ only if it also matches at $v$.

Indeed `kpTraceArchPowers` supplies the matched source powers. The positive
cancellation alternative either produces a full member, which suffices
regardless of $E$, or gives the five exceptional members with exclusions
$E$ at $v$ and the empty set at the other auxiliary place. Take the member
whose sole failure is at $v$. The exact failure condition gives the star
value and `LiftsOutside.eventually` gives the cofinite matching.

For degree one `finiteCharacterLifts_degreeOne` supplies the finite lifts
by projection. Coprimality of one with every positive integer gives
switching transfer by `HasSwitchingTransfer.of_coprime`. Finally the
unitary right action admits a complete orthogonal family by
`exists_orthogonal_irreducible_family`, and one can take $E$ empty.
