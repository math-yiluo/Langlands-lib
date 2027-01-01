# Proof of bounded overlap of Picard translates

`Langlands.GroupScheme.Loop.springerOverlap` proves `SpringerOverlapStatement`
for the action of a commutative centralizer family on the affine Springer
fibre. Work over an algebraically closed field $K$. The groups $J$ and
$G$ are smooth and affine over the disc, and the space $D.V$ with its
$G$-action and the invariant target $C$ are separated over the disc.
The homomorphism $s:J\to G$ identifies $J$ with the stabilizer of the
reference section.

Fix presentations of the local Picard functor and the Springer fibre
with finite type stages. A bounded set lies in a single stage.
For bounded subsets $T,U$ of the Springer fibre, let $W$ be the set
of Picard elements $w$ for which $wT$ meets $U$.
By `stageBound`, it suffices for boundedness of $W$ to interpolate a
subsequence of every sequence in $W$ over the ring $R=\prod_{i\in\mathbb N}K$.

## Interpolating translates

Choose a sequence $w_i$ in $W$ and witnesses $x_i\in T$ with
$y_i=w_ix_i\in U$. Apply the interpolation property from `stageBound`
first to the $x_i$ and then to the corresponding subsequence of the $y_i$.
Reindex the first interpolating point along the second subsequence using
the induced endomorphism of $R$. This gives two Springer points over $R$ whose
coordinates give the two sequences on a common strictly increasing
subsequence. Keep only this subsequence in what follows.

By `sequenceLoops`, the underlying Grassmannian points admit representatives
$g,g'\in G(R((t)))$. Write $g_i,g'_i$ for their coordinates. Choose a
representative $j_i\in J(K((t)))$ for each $w_i$ by `fieldCosetComparison`.
The coset formula `functorAction_coset` and injectivity in `cosetImage`
give $a_i\in G(K[[t]])$ whose image in $G(K((t)))$ is
$(g'_i)^{-1}s(j_i)g_i$. Assemble these integral loops into $a\in G(R[[t]])$
using `sequenceLoops`. The coordinates of $b=g'a g^{-1}$ are precisely
$s(j_i)$.

Each coordinate of $b$ fixes the reference section on the punctured disc.
The target $D.V$ is separated, so `sequenceLoops` implies that $b$ fixes the
section over $R((t))$. The stabilizer hypothesis lifts $b$ to a $J$-loop
and monicity gives its coordinates $j_i$. The class of that lift
interpolates the chosen subsequence of $w_i$. The converse implication
in `stageBound` now places all of $W$ in a single Picard stage.

## Finiteness for families in distinct components

Suppose $l:\Lambda\to P(K)$ sends distinct indices to distinct connected
components for the geometric topology of the Picard presentation $P$.
Then $l(l^{-1}(W))$ lies in $W$ and contains at most one point of each
component. The finiteness clause of `stageBound` makes this image finite.
The component hypothesis also implies that $l$ is injective, so $l^{-1}(W)$
is finite.
