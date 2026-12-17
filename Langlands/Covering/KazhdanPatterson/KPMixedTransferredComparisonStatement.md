# Mixed comparison for the matched quotient tests

`KPMixedTransferredComparisonStatement` is an internal variant of `KPGenuineTransferredComparisonStatement` in which each side of the comparison may also have a continuous contribution. It retains the simultaneous choice of archimedean characters and real labels, and uses `KPMixedBlockIdentity` for the trace formula before separation.

Fix a number field, the degree $n$ and roots of unity, rank $r+1>1$, cocycle parameter, Mezo's first assumption, cover data, compatible completion isomorphisms and a nonzero finite right invariant quotient measure. For all sufficiently large finite sets $V$ of finite places, take the prescribed tame data and uniformizers outside $V$, compatible splittings and Haar measures inside $V$, and an orthogonal decomposition of the discrete part into irreducibles. The assertion asks for linear labels $d$, covering central labels $\delta$ satisfying `TraceCentralLabels` and a realized archimedean trace $\chi_i$ for each spherical cuspidal family $i$. These choices must work for every real level $t$, every matched system of finite tests with the given Haar scalings and every smooth compact archimedean test $g$.

For each such test there must be a smooth compact linear test $g'$ at infinity such that the archimedean linear trace at every $i$ with $d(i)=t$ equals $\chi_i(g)$. Write $L$ for the restricted linear cuspidal word trace with $g'$ and $T$ for the trace of the tame word operator composed with the covering test at $g$. With the prescribed orbital scale $a$, the required identity of word functions is

$$T+G+Q=a(L+H+P).$$

Here $G,H$ have proper block expansions with genuine lower-rank systems allowed. The integral contributions $P,Q$ are diffuse at a common place outside $V$, which may depend on the tests.

`kpLinearRestrictedWordTrace_atomic` uses the restricted cuspidal weights, their scalar bounds and their word trace sum. On the cover, `KPTraceCoverData.traceTest_atomic` deduces smoothing from the central labels and hence trace class. The range of the operator lies in the discrete, genuine, tame fixed subspace, so `tameWordTrace` supplies the required sum and bounds. Thus `KPMixedTransferredComparisonStatement.discrete` applies `KPMixedBlockIdentity.discrete` at the same tests, keeping all the labels, characters and $g'$ unchanged. The implication to `KPInvariantSpectralExpansionStatement` then follows by the genuine block comparison theorem. The mixed comparison itself is an analytic hypothesis.
