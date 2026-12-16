# Image inclusion for the archimedean segment diagram

`segmentImageAtPoint` applies `segmentImageAtPointFromDiscreteDiagram` to
`discreteSeriesSegmentDiagramAtPoint` over \(\mathbb R\) and \(\mathbb C\). The result
is the inclusion of images in Mœglin and Waldspurger, *Le spectre résiduel de
GL(n)*, §I.11 (ii), printed pp. 641–643, with the discrete-series comparison
from §I.8, pp. 633–638.

The reduction uses pointwise refinement to regroup the inducing blocks by their
discrete-series factors. The refined operators factor through the two arrows
compared in the discrete-series diagram, followed by a common operator. The
inclusion survives that common composition. The refinement isomorphisms and
finite compact multiplicities transfer the inclusion back to the original
induced representations. This gives the comparison for all values at the point
specified by `SegmentImageAtPointStatement`.
