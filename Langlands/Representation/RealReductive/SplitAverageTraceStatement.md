# Split averaging and trace transfer

`Langlands.RealReductive.SplitAverageTraceStatement` is S1.5′ of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
In inner type, the full-group measure `μG` is the pushforward of the product
of Haar measures `μ₀` on `⁰G` and `μA` on `A_G`, using multiplication
`(h, a) ↦ ha`. The statement specifies that `μG` is Haar.

For a continuous character `χ` of `A_G`, `splitAverage χ μA f` is the function
whose value at `g` is the integral of `f(ag) χ(a)⁻¹` in `a`. Every ordinary
smooth compactly supported test averages to a smooth test covariant by `χ`
and compactly supported on `⁰G`. Every such covariant test arises this way.
The surjectivity comes from multiplying its restriction to `⁰G` by a smooth
compactly supported cutoff of integral one in the split variable, with the
character factor given by the covariance.

For a Hilbert action with split character `χ⁻¹`, the full-group trace at `f`
for `μG` and the slice trace at the average for `μ₀` have the same graph.
The trace equivalence comes from applying Fubini to `G = ⁰G × A_G` and
using scalar action by `χ⁻¹` in the split integral. For an arbitrary
full-group Haar measure `νG`, the statement takes the positive real ratio
`r` with `νG = r μG` and specifies a full-group trace of `r c` exactly when
the slice trace is `c`.

## Source

R. E. Kottwitz, *On the λ-adic Representations Associated to Some Simple
Shimura Varieties* (1992), (4.1), printed p. 660, uses the slice trace for
covariant tests. The averaging, surjectivity and normalization here come
from the product decomposition and Fubini. Source ID
`kottwitz-1992-lambda-adic-simple-shimura`, PDF SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
