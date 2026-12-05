# Submersion charts for an étale boundary

`exists_fibredAtlas_of_etale_boundary` constructs a fibred atlas on the
complex points of a smooth morphism \(p:Y\to S\) over the source of a base
point chart \(c\). The base is smooth over \(\mathbb C\), and the atlas is
adapted to the image \(Z\) of a closed immersion \(i:D\to Y\) for which
\(p\circ i\) is étale. The theorem assumes \(Z\) is closed in \(Y(\mathbb C)\).
The chart sources cover \(p(\mathbb C)^{-1}(\operatorname{source}(c))\),
and each chart has first coordinate \(c\circ p(\mathbb C)\). Each source
either lies in \(Z^c\) or has \(Z\) given by zero in the fibre coordinate.

The construction uses [`SubmersionCharts`](SubmersionCharts.md). Near a
point of \(Z\), take a submersion chart of \(Y\) and a submersion chart of
relative dimension zero for \(p\circ i\). The inverse of the second chart
gives a local section parameterized by the base coordinates. Use the
embedding \(D(\mathbb C)\to Y(\mathbb C)\) to restrict the ambient chart to
an open set meeting \(Z\) only in the source of the boundary chart. On a
base open set where the section lands in the submersion chart of \(Y\),
the image of \(Z\) is the graph of its fibre coordinate \(\sigma\).
Regularity of the section and the ambient chart gives \(C^2\) regularity of
\(\sigma\). The change of coordinates \((b,v)\mapsto(b,v-\sigma(b))\),
with inverse \((b,v)\mapsto(b,v+\sigma(b))\), sends this graph to the
zero section.

Away from \(Z\), restrict an ordinary submersion chart to \(Z^c\). The
charts in both cases are regular, so their transitions are \(C^2\) over
\(\mathbb C\) and hence \(C^2\) over \(\mathbb R\) by restriction of scalars.
This is the differentiability required by
[`IsFibredAtlas`](../../../Geometry/Ehresmann/FibredAtlas.md) for the
boundary-preserving form of Ehresmann's theorem.
