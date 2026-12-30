# Disjoint roots in the Tits cocycle and the χ-data cochain

`Langlands.Endoscopy.Cover.LeviPartitionStatement` states the subproduct
calculation in Kaletha, *On L-embeddings and double covers of tori over
local fields*, Amer. J. Math. **148** (2026), proof of Proposition 6.3.1,
p. 1282. It uses the products in Definition 3.3.2 and the subsequent gauge
change on p. 1242, and Definition 3.4.5 and Lemma 3.4.7 on pp. 1245–1246.

For three cover data `A`, `B`, `D` on the same torus,
`A.IsPartition B D e` requires an equivalence $e:I\sqcup J\to R$ of the
index sets preserving the Galois action, negation and labels on both
summands. In the application the first summand is $R(S,M)$ and the second
is its complement in $R(S,G)$. The equivalence acts on the indices even
when distinct indices have the same character. Empty summands are allowed.
`A.IsGaugePartition B D e a b p` specifies the restrictions of the positive
set of $p$ to these two summands.

The χ-data, ζ-data and continuity conditions are each equivalent to the
conditions on both restrictions. A gauge on the union is uniquely determined
by two gauges and conversely. In these coordinates the Tits cocycle is the
product of the two cocycles, and the transition between two gauges is the
product of the two transitions. These identities come from splitting the
index sets of the filtered products, with the stabilizers and labels unchanged.

For any two choices of Weil orbit and coset representatives `U` and `V`
there is a choice on the union with the corresponding positive set for which

$$r_{p,\chi}(w)=r_{a,\chi|_I}(w)\,r_{b,\chi|_J}(w).$$

One takes the two sets of orbit representatives together and keeps each
transversal and both of its auxiliary representatives. Hence the same choice
works for every function `art` and every family of values `χ` in this product
identity. With `D.ParameterFormulas` for `art` and continuous χ-data, the
product for `U` and `V` equals $z r_{p,\chi}(w)({}^w z)^{-1}$ for some
single $z$ and any fixed choice of representatives for the full cochain.
Here the action is via the given projection `q`. This uses independence of
representatives in the same gauge. The subsequent comparison of the second
factor with the cochain from the abelianization uses inflation and is a
separate step.
