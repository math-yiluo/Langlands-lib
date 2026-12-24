# Generic invariant points and their marked expansions

Choose homogeneous toral invariant generators \(T\) and a pair of chart
functions \(x_i\) for each generator. On a chart \(s\), `genericPoint`
is the invariant point obtained by taking the corresponding components
of the \(x_i\) as the values of the generators in an overfield \(L\) of
the cover field \(E\).

Suppose the generators have linear action for a deck group homomorphism
\(\delta\) into the root datum automorphisms. Assume the tuple transforms
under the deck group by the corresponding matrices. For an automorphism
\(\sigma\) of \(L\) over the quotient field \(F\), put
\(\xi=\operatorname{deckProj}(\sigma)\). With compatible scalar maps from
the constants and the chart, `genericPoint_equivariant` proves
\[
   \sigma\circ a_s = a_s\circ\operatorname{invariantTransport}(\delta(\xi)),
   \qquad a_s=\operatorname{genericPoint}_s(T,x).
\]
It suffices to check each generator. The action of \(\sigma\) on the
corresponding component is its deck translate by `deckProj_on_chart`.
Taking this component and mapping it to \(L\) is linear, so the
compatibility formula for \(x_i\) gives the required matrix sum.
`LinearAction.evaluate` identifies the sum with transport of the generator.

For a diagonal twist and \(L/F\) Galois, `localExtensionAlg` equips the
marked embedding from `DiagonalDecomposition` with its algebra structure
over the constants. On chart functions the embedding is `localChart`,
which already preserves constants. Applying this equality to each
generator shows that the generic point maps to the point given by the
marked expansions. In particular `localExtension_localPoint` identifies
the result at the twisted branch with `localPoint` of `DiagonalApproximation`.
