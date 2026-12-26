# Reduction to double cosets and the auxiliary kernel

`Langlands.Endoscopy.Transfer.Spherical.unramified` proves
[`UnramifiedStatement`](Unramified.md). It applies the theorem
`unramifiedOfMatching`, which derives `UnramifiedStatement` from
[`MatchingStatement`](Matching.md) and
[`SphericalTestsStatement`](Spherical.md), to the proofs
`Langlands.Endoscopy.Transfer.matching` of the first, in
[MatchingProof](MatchingProof.md), and
`Langlands.Endoscopy.Transfer.Spherical.sphericalTests` of the second, in
[SphericalProof](SphericalProof.md). No fundamental lemma enters the proof.

## Normalized rows and the unit

Write $P(h,k)$ for `Normalized` with the given convergence proofs and
transversals, $L_J$ for the left auxiliary action `A.left` and $S_\delta$
for the normalized stable orbital integral `(S.tests kc).orbital` on the
row $\delta$. The second clause of `MatchingStatement` identifies `Matches`
with equality of the normalized stable orbital rows and the matching rows on
every ambient-regular row. Applied to the two matching conditions in
`PairMatches`, it gives `PairMatches h k ↔ P h k`; the two families of row
equations combine into one family of conjunctions by `forall_and`.

On the unit, `SphericalTestsStatement` gives that both auxiliary actions
return the auxiliary unit and that the right source action of $1$ is the
source test of $1$. Hence `PairMatches 1 1` reduces to `UnitMatches`, and
`UnitMatches ↔ P 1 1` follows from the previous equivalence. The equivalence
for `Compatible` is the pairwise equivalence under the hypothesis
$i(h)=j(k)$.

## The linear lift and the double-coset criterion

Surjectivity of the auxiliary map $j$ gives a linear right inverse $s$ by
`LinearMap.exists_rightInverse_of_surjective`; then $b=s\circ i$ satisfies
$j(bh)=i(h)$.

For any linear lift $b$, the private lemma `spanning` proves the criterion
for a predicate $P$ on pairs that holds at $(0,0)$ and is closed under sums
and complex multiples. The elements $h$ with $P(h,bh)$ form a submodule. It
contains the double-coset elements `HeckeAlgebra.Corner.doubleCoset` by
hypothesis, hence is the entire spherical algebra by
`HeckeAlgebra.Corner.span_range_doubleCoset`. For $i(h)=j(k)$ the
difference $k-bh$ lies in the kernel of $j$, and adding the pair
$(0,k-bh)$ to $(h,bh)$ gives $P(h,k)$. The reverse implication evaluates
compatibility on these two families of pairs. The normalized predicate has
the three closure properties because both actions, the stable orbital
integrals, the matching rows, the source test and $r$ are linear.

## Consequences of compatibility

Full compatibility applies at $(1,1)$, since $i$ and $j$ are unital, and to
the graph of any algebra homomorphism $b$ with $j\circ b=i$. Applying it at
$(0,k-l)$ when $j(k)=j(l)$ gives $S_\delta(L_J k)=S_\delta(L_J l)$ for the
left auxiliary action on every row.

If $j$ is onto, choose a linear right inverse $s$ and let $t$ evaluate every
auxiliary row at the left action of $s(c)$. Independence gives
$t(j(k))_\delta=S_\delta(L_J k)$, and compatibility at $(h,s(i(h)))$ gives
both source formulas at $i(h)$. Two linear maps with the auxiliary formula
agree on the image of $j$, which is all of $C$; this proves uniqueness.
