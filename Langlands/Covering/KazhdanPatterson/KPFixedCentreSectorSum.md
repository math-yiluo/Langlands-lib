# A common expansion for traces in a fixed central sector

`IsKPSectorExpansion` describes an orthogonal family $C$ of genuine discrete
summands with central character $\Omega$. The same family must give the
absolutely convergent expansion of the trace for every trace-class operator
whose image lies in the discrete part, the genuine subspace and the
$\Omega$-eigenspace. Its terms are the traces of diagonal compressions.
The summands index the sum individually, so repeated equivalent copies
contribute separately.

`IsKPDiscreteFamily.exists_sectorExpansion` starts with a chosen orthogonal
family $F$ in this sector satisfying an extra condition $P$ and spanning all
such summands. It builds $C$ so that $F$ is precisely the subset satisfying
$P$. This allows the same indices to be used before and after isolating a
part of the discrete spectrum.

The proof extends $F$ to a full orthogonal decomposition of the discrete
part by `exists_orthogonal_irreducible_family_superset`. It retains just the
genuine summands with character $\Omega$. The full trace expansion from
`hasSum_kpDiscreteTraceWeight` restricts to these indices by
`kpDiscreteTraceWeight_support` and `kpDiscreteTraceWeight_central`.
The compression formula shows that changing the indexing set leaves each
retained term unchanged. A retained summand satisfying $P$ outside $F$ would
be orthogonal to the closed span of $F$ and contained in that span, which
contradicts its nontriviality.

`kpSectorSum_restrict` applies the injective reindexing criterion for
`HasSum` to pass from $C$ back to $F$ whenever the terms vanish off $P$.
It applies to modified weights as well as the original traces.
