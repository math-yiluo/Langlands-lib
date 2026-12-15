# Separating the ordinary discrete term on a truncated quotient

`ordinaryCutoffTrace_split` connects the integrated diagonal of a factored
kernel to `ordinaryCutoffTrace` on the canonical rank-two quotient. This
is an internal operator calculation for the truncated trace comparison.

Write $P$ for the orthogonal projection onto the full discrete spectrum
and $Q$ for the complementary projection. Let $A,C$ act on the canonical
$L^2$ space, assumed separable, with rows $k,m$ on a measurable set $D$
as in `KPRankTwoCutoffRows`. Assume that $A$ and $C^*$ commute with $P$
and that the compression of $A C^*$ to the discrete spectrum is trace
class. Then

$$
\int_D \langle k(x),m(x)\rangle\,dx
= \operatorname{ordinaryCutoffTrace}(A C^*,D)
 + \int_D \langle Q k(x),Q m(x)\rangle\,dx.
$$

Here $dx$ denotes the canonical measure. `continuousDiagonal` denotes
the second integral for the complement of a specified subspace.
The formula leaves its spectral expansion to a separate analysis.

## Proof

`cutoff_rows_split` treats a complete subspace of any separable scalar
$L^2$ space. Apply the row trace formula on the subspace and on its
orthogonal complement. This gives integrability of both projected
pairings. Their sum recovers the original pairing by orthogonality.
The first integral is the trace of $\chi A P C^*\chi$, where $\chi$
is multiplication by $1_D$. Commutation and idempotence identify
$A P C^*$ with the extension by zero of the compression of $A C^*$.
This extension is trace class, so cyclicity and $\chi^2=\chi$ remove
one cutoff. The resulting trace is `subspaceCutoffTrace`, whose
specialization to the discrete spectrum gives the claimed equality.
