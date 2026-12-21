# The signed spectrum from the circle character

For an integral vector $e$, `Cartan.circleTrace e` is the function
$$
  z \longmapsto (N_O\bmod 2)+\sum_j(z^{2e_j}+z^{-2e_j})
$$
on the unit circle. This is the trace for reciprocal pairs of weights
of $z/\bar z$, with one middle entry equal to $1$ in odd degree. It is a
coordinate expression. Identifying it with the trace of a particular Weil
representation is a separate calculation.

`Chamber.circleTrace_iff` says that, for any discrete presentation, equality
with this expression for the increasing chamber weights is equivalent to
`SignedSpectrum x e`. In particular it suffices to compare two functions on
the circle, without specifying either a bijection of indices or the signs.

`circleWeight_independent` uses separation of integer powers on the circle
and linear independence of distinct multiplicative characters. Write the
sum after removing the middle term as a linear combination of these
characters. Its finite coefficient function counts each $e_j$ and $-e_j$.
Equality gives equality of coefficients. At every chamber weight the
coefficient of the reference sum is nonzero, including at zero where the
two contributions add. Thus each chamber weight occurs as some $|e_j|$.
Choose such an index for every chamber weight. Distinct chamber weights
make this map injective, hence bijective on the finite index set. Reading
the signs from $e$ supplies a signed permutation. Conversely, a change of
sign interchanges the two summands and a permutation reindexes the sum.
`Chamber.signedSpectrum_iff` gives the criterion in terms of the plane
spectrum of the standard class.
