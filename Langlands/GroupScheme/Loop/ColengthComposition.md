# Lie colength of a composite

For affine group schemes \(G,H,J\) over \(K[[t]]\), take maps
\(G\xrightarrow f H\xrightarrow g J\) with \(g\) an isomorphism over
\(K((t))\). Then `lieColength_comp` gives
\[
 \ell(\operatorname{coker}d(g\circ f)) =
 \ell(\operatorname{coker}df) + \ell(\operatorname{coker}dg).
\]
Here length takes values in the extended natural numbers. This is an
auxiliary calculation for the change of model in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.8, pp. 48–49. It allows an intermediate
model to be inserted in the Lie comparison.

For linear maps \(U\xrightarrow a V\xrightarrow b W\),
`mapToCompositeCokernel` acts by \(b\) on representatives and
`mapFromCompositeCokernel` acts by the identity. When \(b\) is injective,
`length_coker_comp` verifies exactness of
\[
 0\longrightarrow V/aU\longrightarrow W/baU
   \longrightarrow W/bV\longrightarrow 0
\]
on representatives and applies `Module.length_eq_add_of_exact`.

To apply this to the integral differentials, `differential_injective_of_isIso`
works over any injective ring map \(R\to S\). If two integral tangent
vectors have equal images, their extensions are equal by naturality of
the dual-number description of the Lie kernel and cancellation of the
base-changed isomorphism. The pullback comparison and injectivity of
coefficient change for affine Lie kernels then give equality over \(R\).
Finally, associativity of postcomposition identifies the differential of
the composite with the composite of the differentials.
