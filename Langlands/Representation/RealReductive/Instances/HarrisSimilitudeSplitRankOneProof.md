# The split-rank bound for Harris similitudes

`harrisSimilitudeSplitRankOne` proves
`HarrisSimilitudeSplitRankOneStatement`. It uses the real similitude
description of Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties* (1992), §1, printed pp. 654–655, with
the signatures of the Harris chart. Wallach, *Real Reductive Groups I*
(1988), §2.3.4, printed p. 57, describes the split part
\(\mathfrak h\cap\mathfrak p\) of a θ-stable Cartan. The Library's
`RealReductiveGroup.splitRank` subtracts the dimension of the central
split Lie subalgebra \(\mathfrak p\cap\mathfrak z(\mathfrak g)\) from
the dimension of this split part, following D14.1. The central split
Lie subalgebra is described in Wallach, §2.2.1, printed p. 48.

The Lie algebra equation gives \(x+\sigma(x)=r\,1\) for the tangent
pair \((x,r)\). Removing the scalar \((r/2)\,1\) from \(x\) gives a
matrix in each real chart that is Hermitian and anticommutes with the
signature. The definite blocks vanish. On
\(\mathfrak h\cap\mathfrak p\), the lemma
`RealReductiveGroup.commute_of_mem_cartan_of_mem_pSpace` gives pairwise
commutativity. Subtracting central scalars and projecting to the
distinguished block preserves commutativity. The signature \((n-1,1)\)
gives image dimension at most one.

If the remaining block vanishes, injectivity of the chart identifies
\(x\) with \((r/2)\,1\). The tangent pair then belongs to
\(\mathfrak p\cap\mathfrak z(\mathfrak g)\), so the kernel injects
into the split component of the Lie algebra. Rank-nullity now bounds
the split rank by one.
