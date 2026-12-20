# Selecting the chain from a first derivative

`starChain` proves [StarChainStatement](StarCases.md), the finite selection in
Lemma 7.2.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
p. 125. Write \(\phi = \texttt{S.param}\;\sigma\) and fix the given Weil class
\(\rho\). The lengths \(d=2x+1\) and \(t=2y+1\) at the ends of the chain have the
same parity. Moving by one in the exponent changes the length by two.

The theorem starts with a present block of length \(l\ge 2\). The input on its
derivative says that **if** its multiplicity is one, the derivative at full
multiplicity is nonzero. In this case it is the first derivative. Producing
such a block from Jacquet module data is separate from the selection.

## Why the input length fails the step condition

For a present length \(n\ge 2\), `step` requires multiplicity one, a present
predecessor of length \(n-2\), and unequal corrected signs. At \(n=2\) the
predecessor is formally present and `formalValue` assigns it the value \(1\).
This convention requires no block of length zero in \(\phi\).

The pairing hypothesis from Lemma 7.1.2 (p. 120) gives the corrected value
\(p(\rho,n)\) on each present block by multiplying the tempered generator value
by `correction`. This factor is \(1\) for even lengths and \(-(-1)^N\) for odd
lengths, where \(N\) counts all blocks of class \(\rho\) with multiplicity.
Thus it agrees at adjacent lengths of the progression. By `Criterion.gen_sq`
the tempered values square to one, hence so do the corrected values. The lemma
`alternate` uses equality of squares to turn unequal signs into opposite signs.

If the input multiplicity exceeds one, `step` already fails. Otherwise, suppose
`step` holds at \(l\). Nonvanishing excludes both vanishing conditions in
`Criterion.deriv_eq_none_iff` from Theorem C.4.3 (p. 174).

* For \(l>2\), the predecessor is present, so the tempered signs must agree.
  Their common correction gives equal corrected signs.
* For \(l=2\), the tempered sign cannot be \(-1\), hence is \(1\). The correction
  is \(1\) as well, so the corrected value equals the formal predecessor value.

Either conclusion contradicts `step`.

## Finite descent and the three alternatives

`select` takes the finite set \(A\) of present lengths of class \(\rho\) at least
\(l\) and congruent to \(l\) modulo two. Its subset \(B\) of lengths failing
`step` contains \(l\). Set \(t=\max A\) and \(d=\max B\). Then \(l\le d\le t\),
there is no higher block of this class and parity above \(t\), and every present
length of this class and parity above \(d\) satisfies `step`.

To see that the progression has no gaps, use strong induction on \(t-n\) for
\(d\le n\le t\) of the chosen parity. The top is present by construction. If
\(n<t\), parity gives \(n+2\le t\), so \(t-(n+2)<t-n\). The induction hypothesis
supplies the block at \(n+2\). Since \(n+2>d\ge 2\), `step` there supplies an
actual predecessor at \(n\). This also covers \(d=t\), when only the top is
needed. Applying `step` and `alternate` above \(d\) gives multiplicity one and
alternation throughout the required range.

Thus \(d\) is the first failure on descending from \(t\). An absent predecessor
or equality with its sign gives `CaseA`. Otherwise the signs are opposite.
Failure of `step` then excludes multiplicity one, and presence gives positive
multiplicity. This leaves odd multiplicity greater than one (`CaseB`) or even
multiplicity greater than one (`CaseC`).
