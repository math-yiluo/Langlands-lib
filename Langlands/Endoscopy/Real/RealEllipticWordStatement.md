# Ordering the positive coroots in the spin torus

## The wall statement

Use the integral pair lattice `EllipticSpin.Y` on $m+1$ coordinates. Put $*$ last
and use the upper coroots $e_i-e_j,e_i+e_j$ for $i<j$. This choice of positive
roots and the corresponding a-data are explained in `RealEllipticSpinStatement`.
In `EllipticWord` the height is evaluation against $(m,m-1,\ldots,1,0)$.
A wall is a positive coroot that cannot be written as the sum of two positive
coroots. For the coroot $r=e_i\pm e_j$, the weight `root` evaluates a vector $v$
at $v_i\pm v_j$. The file proves that its value at $r$ is $2$ and that
$s_r(v)=v-(v_i\pm v_j)r$ is an involution.

`RealEllipticWordStatement` asserts for every $m$ that the indexing of the
upper coroots is injective, that the walls are exactly the coroots of height
one, and that reflection in a wall sends every other upper coroot to an upper
coroot. In rank one ($m=0$) the set of coroots is empty. These assertions are
the elementary type D inputs to the word calculation. The expected walls are
the adjacent differences and the sum of the final two coordinate vectors in
rank at least two. Differences with a gap split at an intermediate index, and
sums can be split using a difference and a sum until only the last pair remains.
The two types of reflection respectively interchange adjacent coordinates and
interchange and negate the last two. This explains the statement, which is
separate from the conditional construction below.

## A reduced expression and its inversion sequence

The formula in Kottwitz, *Transfer factors for Lie algebras* (1999), Lemma 4.3,
p. 135, uses the roots $\beta_i=s_{a_1}\cdots s_{a_{i-1}}(a_i)$ for a reduced
expression. Here `act` takes products in that order. The module constructs
such a word conditional on the wall statement. The construction only uses
injectivity and the action off the wall, together with positivity of the
height proved in the file.

For a product $w$, `remaining w` is the set of positive coroots that are
images of positive coroots. `Signed.step` keeps every image in the positive or
negative list. If the remaining set is nonempty, `Signed.ascent` takes a
positive coroot of least height among those with positive image. Any splitting
of this coroot into two positive summands would give a smaller one with positive
image, so it is a wall. If this wall is $a$, `erase` shows that right
multiplication by $s_a$ removes exactly $w(a)$ from the remaining set. Indeed,
all other positive source coroots have positive preimages under the reflection,
and the image of $a$ changes sign.

`enumerate` recurses on the cardinality of the remaining set. Starting at the
identity, `longest` gives a word and an equivalence from its positions to the
upper coroots, since the enumeration is surjective and the sizes agree.
`negative` shows that its endpoint sends every positive coroot to a negative
one. `card_step` proves that an arbitrary wall reflection can discard at most
one index. Therefore `lower_bound` proves minimality among all words with empty
remaining set, in particular among expressions for this same element.

## Rank one lifts

`OnTorus` assumes two identities for each simple homomorphism from
$\mathrm{SL}_2(\mathbf C)$. Its diagonal is the prescribed simple coroot, and
the pinned lift acts on each cocharacter by the wall reflection.
`OnTorus.transport` proves by induction that the product of the first $i$ lifts
acts by `act` at $i$. Thus `OnTorus.coroots` supplies the ordered diagonal
identity `EllipticKostant.Coroots` for any word and equivalence as in `longest`.
`correction_order` reindexes the torus product by this equivalence.

Finally `twisted` applies `EllipticKostant.twisted` to the ordered data
$-i(k_p\pm k_q)$ for a decreasing positive sequence ending with the extra
coordinate zero. The permutation of positions is the diagram action transported
through the equivalence. The conclusion is triviality of the fixed-point class
for the constant upper a-data $-i$. This implication retains the hypotheses of
`RealEllipticKostantStatement` and its geometric application, including the
rank one coordinates, a normalized diagonalizer, real conjugacy, and the
compatibility of the twist with the chosen representatives. The calculation
applies to the splitting term in Kaletha–Mezo,
[arXiv:2605.06922v1](https://arxiv.org/abs/2605.06922v1), Lemma 6.10.5, for
AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix E.1.
See also Kaletha, [arXiv:1204.0132v2](https://arxiv.org/abs/1204.0132v2), Lemma 4.2,
for the pinning convention.
