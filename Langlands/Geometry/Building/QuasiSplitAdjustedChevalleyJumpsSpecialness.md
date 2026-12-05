# Special points from vanishing extended affine roots

The geometric argument follows Kaletha and Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
Definition 1.3.39, printed p. 29 (PDF p. 60), and Proposition 6.2.8,
printed pp. 216–217 (PDF pp. 247–248). The ordinary and extended affine
root sets are those of Definition 6.3.4, printed p. 218 (PDF p. 249).

For integer valuation building data \(B\), the predicate
`IntegerValuationBuildingData.HasVanishingExtendedRoot x a` says that
there is an extended affine root with linear part \(a\) whose value at
\(x\) is zero. By the description of extended roots from root group
elements, this is equivalent to the existence of a nonidentity element of
the \(a\)-root group with valuation zero at \(x\).
`HasVanishingExtendedRoot.weylAction` transports the predicate by
conjugation under normalizer elements fixing \(x\).

`IntegerValuationBuildingData.isSpecialPoint_iff_indivisible` characterizes
specialness by this predicate for every indivisible relative root. Each
extended affine root or twice that root is an ordinary affine root, so
ordinary and extended roots determine the same hyperplanes. The proof
compares kernels of linear parts. When the kernels for roots \(a,b\)
coincide, pairing with the coroot of \(a\) gives the lattice equality
\(2b=\langle b,a^\vee\rangle a\). After changing the sign of \(b\) when
needed, the root multiplier bound and indivisibility of \(a\) give
\(b=a\) or \(b=2a\). A zero valuation element yields an opposite factor
pair whose reflection fixes \(x\) and changes the sign of the root.
The doubling axiom for valuations passes a zero value on the \(2a\)-root
group to the \(a\)-root group. Conversely every relative root is
indivisible or twice an indivisible root, so the vanishing roots in those
directions cover the required parallel classes.

`IntegerValuationBuildingData.exists_normalizer_to_simple` assumes a
generic integral cocharacter and a vanishing extended root at \(x\) for
each simple relative root. For each such root the proof uses a
zero valuation element and an opposite factor pair to realize the
simple reflection by an actual normalizer element fixing \(x\).
Induction on the reduced root pairing of the indivisible relative roots
then sends every indivisible root to a simple root. In the reflection
step the proof composes the element supplied by induction with the
inverse of the simple reflection representative. In the negation step
it reflects in the simple root already reached.
`IntegerValuationBuildingData.isSpecialPoint_iff_simple` pulls the
vanishing root back under these normalizer elements and applies the
indivisible-root criterion.
