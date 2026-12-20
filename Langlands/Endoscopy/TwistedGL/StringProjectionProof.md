# The normalized projection for the centered GL strings

`stringProjection` proves `StringProjectionStatement` for p-adic general
linear groups of positive rank. It starts with the discrete series of the
individual summands. This is the representation-theoretic construction of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §3.3,
pp. 66–69, especially Lemma 3.3.1 on p. 69. The construction uses neither a
choice of a local Langlands correspondence nor the twisted diagram of §3.4.

## Passing between the orders

At zero-based position \(k\) of a string of degree \(d\), the doubled
exponent is \(d-1-2k\). Its half is the exponent of p. 67 at position
\(k+1\). By `Strings.levels_strictAnti`, the distinct doubled exponents in
each row decrease strictly. Casting to the reals and dividing by two
preserves this inequality. At a flattened position \(a\), the inverse of
`flattenBlockEquiv` recovers the pair of indices `A.label a`. With outer
shift zero, `firstParameter` there is precisely
\[
  s_a = \tfrac12\,\mathrm{exponent}(a) \in \mathbb C.
\]
For \(r=\texttt{A.secondOrder}\), `Strings.second_lt_iff` compares two
positions by decreasing doubled exponent, breaking ties by increasing
outer index. In either case \(\operatorname{Re}s_{r(i)}\) is weakly
decreasing in \(i\). These are the two orders of p. 68.

## The quotient and the embedding

Apply `unitaryStringRows` to the discrete series. Each untwisted
weight block is irreducible, admissible and tempered. This holds also on
the flattened list by evaluating the row assertion at the recovered pair
of indices. Hence `reorderingNonzero` gives a unique normalized
reordering \(R_2:I_2\to I_1\), where \(I_2\) reads the blocks in order
\(r\) and \(I_1\) in row order. The target is identified by the transport
in `IsReorderingValue`.

The strict row inequalities imply the weak ones required by
`rowQuotientFactorization`, so regular normalized presentations of the row
reversals exist. Fix any such family and denote the row images by \(L_i\).
At zero outer shift the same theorem gives the factorization
\[
 I_1 \xrightarrow{q} I_B(L,0) \xrightarrow{j} I_1^{\mathrm{rev}}
\]
with \(q\) surjective, \(j\) injective and \(jq\) the normalized operator
for simultaneous reversal within the rows. Both normalized operators use
the given additive character and self-dual measure.

`unitaryStringRows` also supplies a Speh family. For **every**
such family, its row products \(\pi_i\) are unitarizable irreducible
quotients of the twisted rows. Apply `langlandsProjectionOrderedRows` to
these quotients. Each \(L_i\) is the irreducible head of its row, hence
an irreducible quotient, and comes with an isomorphism to \(\pi_i\).
Pulling unitarizability back along the underlying representation
equivalence gives unitarizability of \(L_i\). The same theorem identifies
\(I_B(L,0)\) up to isomorphism with the normalized induction of the
\(\pi_i\).

Finally, use its projection assertion at \(r\) for every operator
\(R_2\) satisfying `IsReorderingValue`. The map `langlandsProjection`
is exactly \(qR_2\), with the first-order reversal corestricted to
its image as on p. 69. It is a
nonzero surjection onto the irreducible head of \(I_2\). The scalar
assertion in `IsStandardProjection` gives the additional conclusion that
every intertwiner from \(I_2\) to \(I_B(L,0)\) is a scalar multiple of
this composite.
