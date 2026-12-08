# The split-rank bound for Harris similitudes

`Langlands.RealReductive.HarrisSimilitudeSplitRankOneStatement` states
`(harrisSimilitude D C).HasSplitRankAtMostOne` for every central simple
unitary datum `D` and every Harris signature chart `C`, with the same field
and algebra hypotheses as `harrisSimilitude`. The real ambient algebra has
finite dimension using `D.finite_rat`.

R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties* (1992), §1, printed pp. 654–655, gives the similitude group
and identifies the real points of the multiplier kernel as a product of
unitary groups. The Harris charts give signature `(n − 1, 1)` at the
distinguished place and definite signatures at every other place. The
derived bound comes from the off-diagonal Hermitian part at the distinguished
place after removing the central real scalar direction, with the Cartan
convention in `RealReductiveGroup.splitRank`.
