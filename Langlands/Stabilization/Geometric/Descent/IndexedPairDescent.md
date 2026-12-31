# Ordinary descent on representatives of unipotent classes

`MeasuredOrbit.IndexedDescent` reduces the ordinary descent input of a
measured presentation to one rational Jordan product for each local
unipotent class of the descendant that has a rational representative.
The product `indexedPair` multiplies the fixed semisimple lift by the
image of the chosen rational representative of the index.

`PairIdentity` records the input at a pair \(b\) and an ambient orbit
\(x\). In `IndexedDescent` the key of \(x\) must be the indicated pair,
and the pair must meet the levels. One needs a unipotent descendant
representative \(y\) of the local class of the factor, measures \(m,n\)
with orbital ratios and a matching scale \(z\). On matching test germs
the ambient integral is \(z\) times the descendant integral. The required
identity for the raw coefficients \(f,g\) is
\[
 f(x,m)=i(S,s)\,|\operatorname{Stab}(b)|^{-1}\,g(y,n)/z .
\]
Here \(i(S,s)\) is the semisimple weight in the source group, and the
stabilizer is the rational component stabilizer of the local unipotent
class. These are the factors of James Arthur, *A stable trace formula I.
General expansions*, (2.4), with the orbital measure convention of
(1.4). The central-unit divisor belongs to the subsequent projection
(2.6).

## Transport and the cover

Suppose realized row masses agree over the given semisimple image at
nonzero weight. For pairs in the same simultaneous class whose descendant
factors are locally conjugate, `PairIdentity.transport` keeps the
descendant representative and measure. It moves the ambient measure by
conjugation and central translation. The matching scale picks up the
inverse character and the raw coefficient picks up the character itself
by `AgreesOver.moved`. The stabilizer orders are equal. Thus the identity
holds with the new pair and measures.

For an arbitrary pair `existsUnique_pairAt` finds its index by local
conjugacy in the connected descendant. This gives simultaneous
equivalence with central unit and rational conjugator both equal to one.
Transport proves `PairDescent`. Conversely, under the descendant level
bound, admissibility and the stated level and finiteness hypotheses,
`UnipotentIndices.meets` gives the outside-level condition for the
chosen unipotent point. The product meets the ambient levels. Its orbit
has the required semisimple image, so `PairDescent` applies.

`agrees_cover_iff_indexed` combines these implications with
`RawInvariant.agreesOver_iff_covariantAt` in one resolved coefficient
system. The ordinary identities form a finite family **at each chosen
bounded lift** by local unipotent finiteness. The equivalence retains
the existence of measured presentations in that system, the covariance
conditions and local finiteness. It does not establish finiteness of
the entire rational fibre or the invariant coefficient expansion needed
for the outer sums of Arthur, *A stable trace formula II. Global descent
formulas*, (1.4) and (2.8).
