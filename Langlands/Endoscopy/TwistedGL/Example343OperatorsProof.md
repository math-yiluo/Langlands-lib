# Normalized intertwining operators in Example 3.4.3

`Langlands.Endoscopy.TwistedGL.example343Operators` proves
[`Example343OperatorsStatement`](Example343OperatorsStatement.md). These are
three assertions about the diagram in AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, Example 3.4.3, pp. 77–78.
The proof uses the normalized cocycle, the segment diagram and the
irreducibility criterion for products of segment heads. It works with the
specified additive character and self-dual measure throughout.

Write $I(s)$ for normalized induction from the four trivial singleton blocks
with exponents $s$, and $N(r,s)$ for the normalized operator from $I(s)$ to
$I(rs)$ when regular. Permutations act by moving entry $i$ to $r(i)$.
Positions in this explanation start at one.

## The top swap

The trivial line of $\mathrm{GL}_1$ is irreducible and square integrable
modulo the center. In `line_properties` the proof transports square
integrability to the lifted line and obtains admissibility and unitarizability.
For these inducing blocks, the tempered holomorphy and cocycle theorems give
regularity if $\operatorname{Re}(s_i-s_j)>-1$ for all inversions of $r$,
and bijectivity if $|\operatorname{Re}(s_i-s_j)|<1$ on those inversions.
At $(1,0,0,-1)$ the only inversion of $(23)$ has gap zero. This proves
`top_bijection`.

## The image of the middle composite

For a centered decreasing row $k/2,k/2-1,\ldots,-k/2$, `row_image`
identifies the image of its reversal with the trivial line of
$\mathrm{GL}_{k+1}$. By `exists_centeredSegmentHead` the image is
isomorphic to an irreducible quotient of the decreasing induction.
`descending` identifies that induction with the descending segment
induction starting from the character of exponent $-k/2$. The Zelevinsky
constituent supplied by `segmentZelevinskyConstituentExistence` is its
irreducible head and occurs as a subrepresentation of the ascending
induction. The head property identifies the two quotients.
`segmentRankOneZelevinskyCharacter` gives the action on this constituent
by the product of determinant powers of exponents $k/2$ and $-k/2$.
These cancel. An irreducible representation with trivial action is
isomorphic to the lifted trivial line, as shown by `trivialEquiv`.

Set $b=(34)$ and $a=(13)$. Their successive moves are

$$
(1,0,0,-1)\xrightarrow{b}(1,0,-1,0)\xrightarrow{a}(-1,0,1,0).
$$

The intermediate exponents are the centered rows of lengths three and one,
and $a$ reverses the rows internally. The inversion inequalities give
regularity of $b$ and $ab$ at the start and of $a$ at the intermediate
point. `normalizedValue_comp` identifies the value for $ab$ with the
composite.

The lemma `rows` applies `squareIntegrableSegmentDiagram` with auxiliary
permutation the identity and row centers zero. The initial exponents are
weakly decreasing, the identity preserves order within each row, and the
centers are equal. These verify the three diagram inequalities or order
conditions. To compare the full value for $ab$ with the diagram, the proof
restricts its regular presentation along the affine map that adds a variable
center to each row and then undoes $b$. The diagram gives an injection $E$
from the induction of the row images at zero and both inclusions between
its image and the image of the restricted value at zero. Equality of
sections follows from equality at every group element. By `factor`, each
value of the composite has a unique preimage under $E$, and this prescription
defines a surjective intertwiner $q$ with $E q=N(a,bs)N(b,s)$. Substituting
the row identifications yields the specified induction from the trivial
blocks of ranks three and one.

## The dotted operator

Suppose a presentation for $w$ were regular at $(0,-1,0,1)$. Its regular
locus is open, so `perturb` obtains $0<t<1$ where it is still regular at
$s_t=(0,-1+t,0,1)$. Then

$$
w s_t=(-1+t,0,1,0),\qquad b w s_t=(-1+t,0,0,1).
$$

The inversions of $bw$ are $(1,2)$ and $(1,3)$, with gaps $1-t$ and zero.
Thus $N(bw,s_t)$ is bijective. The swap $b$ at $w s_t$ is regular since
its gap is $1$. By the cocycle $N(b,w s_t)N(w,s_t)=N(bw,s_t)$, so
$N(b,w s_t)$ must be surjective (`onto_last`).

Group the four singleton blocks into pairs. The permutation $b$ acts by the
identity on the first pair and by reversal on the second. Both inner
operators are regular. `blockDiagonal_normalized_value_flat` expresses the
full operator, through induction in stages and a target identification, as
the map induced from those two values. In `onto_inner` the proof first
transfers surjectivity through these equivalences. Evaluation at the
identity is surjective on the target smooth induction by the local section
theorem. It intertwines the induced map with the tensor product of the
block maps, so that tensor product is surjective as well.

Each inner target is nonzero, again by evaluation and nonvanishing of a
finite tensor product of nonzero spaces. If some factor map missed a
vector, quotient its target by its range, leaving the other targets
unchanged. The resulting map of tensor products is onto a nonzero space,
yet kills the image of every pure tensor under the original product map.
This contradicts surjectivity (`onto_tensor`). Hence the reversal on the
second pair at $(1,0)$ would be surjective.

By `langlandsQuotientImage` this reversal has irreducible range. Surjectivity
would make its target, the induction at $(0,1)$, irreducible. But the two
singleton segments are twists of the same supercuspidal line by consecutive
exponents. `isLinked_complexTwistSegment_iff_of_eq` gives linkage, and
`induced_isIrreducible_iff_not_isLinked_pair` gives reducibility. This
contradiction proves failure of holomorphy as a family in all four
exponents.
