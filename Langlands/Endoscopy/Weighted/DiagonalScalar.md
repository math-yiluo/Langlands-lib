# Scalar extension of a diagonal chart

For a diagonal chart \(D\) over \(K\), write \(A_n(D)\) for the ring
with equations \(z_i^n=a_i+b_i t^n\). For a field extension \(L/K\),
`extend` applies the embedding \(K\to L\) to the coefficients. Its
injectivity preserves the nonvanishing of the constant terms and the
two-by-two determinants.

`baseChangeEquiv` is the \(L\)-algebra isomorphism
\[
 L\otimes_K A_n(D) \simeq A_n(D_L).
\]
The map from left to right extends `scalarMap`, which takes each
coordinate to its namesake over \(L\). The inverse sends \(t,z_i\)
to \(1\otimes t,1\otimes z_i\). The equations hold on these elements
by functoriality of the inclusion of the second tensor factor. Checking
both composites on the parameter and the root variables suffices by
the universal properties of the chart and the tensor product.

For finitely many equations with \(n>0\) and all \(b_i\ne0\),
`connected_tensor` deduces that the spectrum on the left is connected
for every \(L/K\). It transports connectedness from `DiagonalConnected`
applied to the extended coefficients.
