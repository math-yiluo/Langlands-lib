# The quotient measure before inserting the character and the weight

This is the measure step between (3) and (4) in Waldspurger, *À propos
du lemme fondamental pondéré tordu*, §4.4, pp. 145–146. It is also
useful for isolating the central projection calculation in §5.7.

Write \(G\) for the rational ambient group, \(T\) for the stabilizer
of \(X\), \(H\) for the covering group, \(j:H\to G\) for its map, and
\(R\) for the subgroup containing \(T\) in which the representatives
are chosen. Assume \(j\) continuous with normal image and
`GeneratesModuloCover j R`. Let \(a_i\in R\) represent the finitely many
double cosets \(T\backslash R/j(j^{-1}(R))\) without repetition.
Set \(S_i=j^{-1}(a_i^{-1}Ta_i)\), expressed by `IsStabilizer`.

For compatible quotient measures with `MatchedHaar` data on each pair,
the charts \(S_i h\mapsto T a_i j(h)\) are open embeddings whose
images partition \(T\backslash G\). The pushforward of each quotient
measure is the restriction of the ambient quotient measure to that
image. Thus the ambient measure is the sum of the pushforwards,
and integrating any integrable complex function gives the sum of its
integrals pulled back by the charts.

The local product data in `MatchedHaar` require the same factor for
the ambient and stabilizer Haar volumes. `QuotientChartStatement` is
the cancellation calculation yielding ratio one. No invariance of the
chosen function under the representatives is required.
