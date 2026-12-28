# Descent in frame chart coordinates

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), uses change of frame to present the
Picard stack as a quotient. The following construction isolates the
descent calculation for a chart in an fppf stack. Its intended cover is
the torsor of frames, but the calculation works for any single fppf
surjection.

Let $A$ be an object over a chart $U$, and let $a:Z\to U$ be a chart
map on a cover $Z\to T$. For two arrows $v,w:Y\to Z$ over $T$,
`FrameChartCocycle` gives an arrow from $(av)^*A$ to $(aw)^*A$. It
requires identity on the diagonal, composition on triple overlaps and
compatibility with restriction. In particular every such arrow is
invertible, with inverse given by exchanging the two maps.

`transition` conjugates the chart arrow by the composition isomorphisms
to obtain an arrow from $v^*a^*A$ to $w^*a^*A$. Pseudofunctor
associativity gives `transition_natural`. These arrows give the descent
datum `data` for the singleton family. An isomorphism to the descent
datum of a global object supplies the comparison on $Z$.
`comparison_comm` rewrites the descent square using direct pullbacks,
and `comparison_arrow` recovers the original chart arrow as the first
restricted comparison followed by the inverse of the second.

`effective` applies the stack property and returns the global object,
the comparison isomorphism, and the overlap formula. The construction
assumes the chart arrows and does not itself supply a quotient torsor.
