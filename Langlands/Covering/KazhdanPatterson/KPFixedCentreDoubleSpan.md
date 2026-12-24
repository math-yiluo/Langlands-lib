# Products of traces of doubly nonelliptic members

This is a conditional application of `HasKPCrossComparison.span` to the
fixed-centre orbital products. Write $a$ for a place outside the finite set
$Y$ and $b,w$ for two distinct places of $Y$. For a family $\mathcal B$,
`doubleNonelliptic` consists of its weak lifts with the prescribed centre
which match outside $Y$ and have nonelliptic components at both $b$ and $w$.

`HasFiniteOppositeTypes v u B` requires that for each elliptic power test
at $u$, the members of $B$ with nonzero isotypic trace on that test give
only finitely many isotypic characters at $v$. The condition quantifies over
local split data and Haar measures at the two places. The finite set of
characters may depend on the test.

## The joint span

`HasOrbitalProducts.double_span` assumes fixed-centre targets, a sector
expansion $X\subseteq\mathcal B$ with local models, admissibility and the
orbital products for $Y$. Assume auxiliary discrete series at $a,b$.
Among weak lifts in $X$ elliptic at $a$, assume that at most one is elliptic
at $b$, and likewise at $w$, and that ellipticity at either of these places
implies matching there. Suppose $X$ has no full lift. Assume finite opposite
types in both orders on `doubleNonelliptic`.

For any finite sample of pairs of elliptic power tests $(g_k,f_k)$ at $b,w$,
the vector of products of target traces on these pairs lies in the complex
span of the corresponding vectors of products of isotypic traces from
`doubleNonelliptic` with elliptic star components at both places. Each
spanning vector uses a single member at the two places and for the entire
sample. The conclusion permits zero target traces.

## Proof

Every member in the orbital sum matches outside $Y$ and is elliptic at $a$.
In forming the list of characters at $b$ needed for the tests $f_k$, one
can therefore take a finite union over the sample and add the two possible
elliptic competitors. Repeat with the places exchanged. Take representatives
in $X$ and include the possible competitor at $b$ also for use at the other
places of $Y$. Equality of characters implies equivalence of the local
models by character separation, so `sector_type_tests` gives simultaneous
selectors killing every listed mismatch and detecting the target.

A term matching at both $b,w$ would be a listed competitor at $b$.
Survival of all the other selectors would then imply a full lift.
For a term missing both places, the matching hypothesis forces
nonellipticity at both. Nonzero product on a sampled pair gives both
star conditions by `sector_elliptic_value`. Apply the joint span lemma,
replace the sector traces by isotypic characters and enlarge the indexing
set from the surviving sector members to the stated subset of $\mathcal B$.
