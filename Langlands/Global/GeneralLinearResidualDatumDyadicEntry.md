# Translation bounds on the dilated planes

For a real profile $r$, index $k$ and scalar $p$, `IsDyadicProfile` means
$p r_k\le 0$ and $p(r_k-r_i)\le 1$ for every $i$. These conditions arise by
translating one packet by $-pt$ in slot $k$ and the other by $-pu$ in that
slot, with an additional fixed shift of the second packet.

`HeightIntervalChart.HasDyadicMass.entry_bound` assumes that the real slots
are $(1+2^{-n})r$ and the kernels have dyadic mass. For $0\le u\le t\le 2^n$
and a Weyl permutation $\tau$, the moving part of the logarithm of the test
norm is
$$
 (1+2^{-n})\big[p r_k(t-u)+p(r_k-r_{\tau k})u\big]\le 1+u.
$$
The fixed shift contributes a bounded factor by continuity on the compact
interval of dilation factors $[1,2]$. The norm depends only on the real
slots. Pulling it out of the integral of the absolute value leaves the
mass bound, so the entry is bounded by a constant times $n^{D.k-1}e^u$.

On the singleton chart `DatumGramContour.HasPoleSegments.mem_dyadicGram`
uses `HasPoleSegments.dyadicMass` when the retained gaps are at least one
and those starting away from $k$ are at least two. The regular segment
identity `HasRegularPlaneSegment.entry_eq` expresses the same grouped
entry on the far plane as a sum of the near-plane entries at each scale.
Summation proves membership in `dyadicGram` with exponent $b-1$ for $b>1$
blocks. This derives a bound on the full range of the two times from the
individual integral estimates.
