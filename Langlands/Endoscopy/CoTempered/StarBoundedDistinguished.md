# The distinguished summand and the standard degree bound

The one-factor reduction of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[Local intertwining relations and co-tempered A-packets of classical groups](https://arxiv.org/abs/2410.13504v3),
Corollary 6.5.2 and §7, uses one summand over an inducing occurrence.
`StarDistinguishedAt L x` asks for such a summand for each residual occurrence,
for every one-factor presentation at `x`, every realized multiplicity table
and every splitting of that realization. On its inclusion the normalized flip
must act by the component character specified by the matched occurrence.

`StarBoundedDistinguishedStatement` records a consequence of the indexing in
`StarBounded`. At each key of degree at most the bound, the second endoscopic
character identity restricts to the cut assignment. Conversely, the distinguished
summand assertion on that assignment gives `StarDistinguishedAt` on the original
one. These implications are independent. The restriction has all the residual
occurrences needed for the second implication by degree balance at the Levi.
