# Specializing comparison maps to a common local group

For a [component localization](../LocalProduct.md) over \(K/F\),
`coefficientEquiv` identifies the \(K\)-points of the global form
with the rational points of its local component. It uses
[base change on coefficient points](../../../GroupScheme/GaloisPointRational.md)
followed by the given isomorphism.

Take global charts \(C,D\) and a [lifted parameter](PureTransportLocal.md)
changing the first cocycle to one matching the second over \(K\).
Suppose the adjusted first chart and the second chart are both
[compatible](PureFamilyLocalization.md) with a single local chart \(M\)
via the respective localizations \(l,m\). Write \(f_t,g_t\) for the two
[regular comparison maps](PureTransportMaps.md) specialized at this
parameter. `map_coefficient` and `symm_map_coefficient` give

\[
 m_*(f_t(x))=l_*(x),\qquad l_*(g_t(y))=m_*(y).
\]

To test equality, extend local points to \(\bar K\), apply the chart
of \(M\), and forget the base change. This is injective by faithful
flatness and the two point equivalences. Compatibility then expresses
the result in each global chart. The lift identifies the conjugation
in the adjusted chart with conjugation by the coordinate of \(t\).
The two comparison formulas on geometric test schemes give the desired
identities by naturality of the product pairing.
