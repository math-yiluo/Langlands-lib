# Eventual vanishing of first cohomology on the character side

`characterH1Vanishing` proves that every continuous crossed homomorphism
from the absolute Galois group into a finite character module `M ι i`
becomes a coboundary after inflation to some index `j ≥ i`. This is the
vanishing of the direct limit of the first cohomology groups used in
T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations* (2018), Lemma 3.5.3. It is the consequence
of the character sequence and the degree-one vanishing arguments in
Lemmas 3.4.2–3.4.4, expressed on cocycles rather than using the long exact
sequence. The Lean result does not require admissibility for this
particular vanishing, and it does not assert that each individual
first cohomology group is trivial.

In `exists_character_coboundary` continuity and discreteness give an open
normal subgroup on which the cocycle is zero. Refine the index to use a
subgroup contained in this one and in the original level subgroup, and
insert one auxiliary finite place. The inflated cocycle $z$ now factors
as a function through the finite quotient of this refined index. Choose
a representative $s(\theta)$ of each coset. The cocycle identity gives
\[
 b(v,\theta)=-z(s(\theta))(v,\theta),\qquad
 z(\sigma)(v,\theta)=b(v,\sigma^{-1}\theta)-b(v,\theta).
\]
This matrix has the requisite support, torsion bound and zero column
sums, but it need not have zero sums over the local decomposition groups.

For each infinite place the sum of $b$ over a local coset is independent
of the coset: differences under left translation are sums of $z$ and
hence vanish. If the local quotient has order two, subtract a constant
half of this sum from that row, allowing twice the old exponent. If the
local quotient is trivial, the entire row is zero, since the corresponding
row of $z$ is zero. The constant placed in the auxiliary finite row
restores the zero column sums. These changes are independent of $\theta$
and do not change the coboundary formula.

`exists_index_dvd_card_fibre` then supplies an enlargement whose local
quotient maps at the finite places in the support have fibres divisible
by the new exponent. Pullback to the enlarged index kills each finite
local sum by grouping its terms over those fibres. The infinite local
sums are already zero and stay zero: an order-two quotient remains
order two at those places, while the rows with trivial quotient at the
old index pull back from zero. Thus the resulting matrix belongs to
`characters ι j` and gives the desired primitive.
