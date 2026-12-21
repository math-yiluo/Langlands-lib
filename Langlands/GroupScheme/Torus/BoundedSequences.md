# Bounded sequences in a valued field

For a valuation subring $O$ of a field $L$, write $v$ for its multiplicative
valuation. The subring `boundedSequences O` of $L^{\mathbb N}$ consists of
sequences $z$ satisfying $v(z_i)\le b$ for one value $b$ independent of $i$.
The ultrametric inequality gives the maximum of two bounds as a bound for
a sum. Multiplication multiplies bounds, and negation preserves them.

`BoundedSequencesStatement` asserts that this subring $B$ contains
$O^{\mathbb N}$ and that $z^n\in B$ implies $z\in B$ for each positive integer
$n$. If $O$ is a discrete valuation ring, it further asserts that for every
unit $x$ of $L^{\mathbb N}$ there is a unit $y$ of the same ring with both
$y^n/x$ and $x/y^n$ in $B$. Equivalently the quotient of the group of unit
sequences by $B^\times$ is divisible.

These elementary valuation properties supply the bounded subring and unit
hypotheses of `BoundedTranslationStatement` for discrete valuations. They
arise in bounding translates of affine Springer points as in Ngô §3.4.
The relevant observation for divisibility is that the orders in the
factorization by a uniformizer can be divided with bounded remainders.
