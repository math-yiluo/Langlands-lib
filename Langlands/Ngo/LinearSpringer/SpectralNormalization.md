# The branches of a spectral order

`Langlands.Ngo.LinearSpringer.SpectralNormalizationStatement` gives the
structure used at the beginning of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.6, pp. 45–46. It separates the decomposition and
valuations from the tame discriminant computation. These structural assertions
make sense over an arbitrary coefficient field $k$.

Let $O=k[[t]]$, $F=k((t))$ and let $P$ be monic of positive degree $r$ with
separable generic fibre. The integral closure of $O$ in the spectral algebra
$E$ is finite free of rank $r$. By `SpectralOrderStatement` this subring is
also the integral closure of the spectral order. The set `Branch P` of
connected components of its prime spectrum is finite of cardinality at most $r$.

More precisely there is a product decomposition of $E$ into finite separable
fields $L_i/F$ of total degree $r$. Each ring of integers $D_i$ is the
integral closure of $O$ in $L_i$, a DVR with fraction field $L_i$, finite
free over $O$ of rank $[L_i:F]$. The product isomorphism on rings of integers
commutes with the field decomposition. The index set is in bijection with
`Branch P`, with the component of every prime pulled back from $D_i$ equal
to the image of $i$.

The homomorphism from $E^\times$ to integer functions on `Branch P` records
the normalized valuation of each coordinate. In Lean `Multiplicative` writes
the additive group of functions multiplicatively. The displayed factorization
as a unit times a power of an irreducible fixes the sign and scale. The map
is surjective and its kernel is the image of the units of the normalization.
