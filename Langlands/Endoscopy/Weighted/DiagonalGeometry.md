# Geometry of a descended diagonal chart

Let \(B\) denote either fixed ring `rationalPatch` of a diagonal pencil,
with \(n>0\), and \(A\) the corresponding ring `Patch` over \(K\).
The parameter \(t\) is invariant under transport and gives a map
`project` from \(k[X]\) to \(B\). It is fixed under the descended cyclic
action, and its value at `marked` is zero.

The composite \(k[X]\to B\hookrightarrow A\) factors as
\(k[X]\to K[X]\to A\), by evaluation on \(X\). The second arrow is
finite and injective by `DiagonalTower`. The first is injective by
injectivity on coefficients. It is finite because the identification
\(k[X]\otimes_k K\simeq K[X]\) carries scalar extension to the coefficient
map and \(K/k\) is finite. Thus the composite is injective and finite.
The submodule \(B\subseteq A\) over the Noetherian ring \(k[X]\) is
finite. This proves `finite_project` and `injective_project`.

The primitive root in the pencil ensures \(n\) is nonzero in \(K\).
The smoothness calculation for the split chart thus applies. The
isomorphism `splitEquiv` identifies the split chart with the base change
of the fixed ring, and smoothness descends by faithful flatness.

For any algebraically closed extension \(L/k\), choose a \(k\)-embedding
\(K\hookrightarrow L\). Cancelling the intermediate base change gives
`splitOver`
\[
 L\otimes_k B \simeq L\otimes_K(K\otimes_k B)
                  \simeq L\otimes_K A .
\]
The nonvanishing of the slopes lets us apply
`DiagonalChart.connected_tensor` to the right hand side. Transporting
connectedness along the induced homeomorphism of spectra gives
`connected_over`.
