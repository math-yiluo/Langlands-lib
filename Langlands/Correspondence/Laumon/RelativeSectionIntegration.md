# Relative integration along a proper morphism

Let \(f:X\to Y\) be a proper morphism of separated finite-type schemes over
a field \(k\) of prime characteristic different from \(\ell\). The module
works in the bounded constructible category with \(\overline{\mathbf Q}_\ell\)
coefficients. The map `relativeIntegral` sends a class
\(\gamma:\mathbf 1_X\to Rf^!\mathbf 1_Y\) to an endomorphism of
\(\mathbf 1_Y\).

Use the monoidal pullback unit isomorphism
`pullbackUnitIso` to view \(\gamma\) as a map
\(Lf^*\mathbf 1_Y\to Rf^!\mathbf 1_Y\). Transpose that map under
\(Rf_!\dashv Rf^!\) and precompose it with the unit of
\(Lf^*\dashv Rf_!\). The latter adjunction comes from properness and
\(Rf_!\simeq Rf_*\). Naturality of transposition and the comparison between
the two pushforwards give `relativeIntegral_eq`. It expresses integration
as the composite of `properUnitClass` with the exceptional transpose of
\(\gamma\). When \(Y=\operatorname{Spec} k\),
`relativeIntegral_toPoint` identifies this with `BorelMooreSection.integral`
by the equality of the two unit classes.

For a cartesian square with horizontal maps \(g':X'\to X\) and \(g:Y'\to Y\)
and vertical maps \(f'\) and \(f\), `map_relativeIntegral` says that pulling
back the integral along \(g\) gives the integral along \(f'\). On the
class, the transport is ordinary pullback along \(g'\) followed by the
exceptional base-change map \(Lg'^*Rf^!\to Rf'^!Lg^*\).
The pullback unit isomorphisms identify the source and target units.

The proof transposes exceptional base change using the counit and uses
naturality of compact-support base change to move the transpose across the
square. Compatibility of the ordinary adjunction unit with proper base
change then identifies the two composites. Coherence of the monoidal
pullback unit under composition supplies the comparison around the square.
The construction and the calculation thus come from the adjunctions and
base-change maps in `WeilConjectures.TraceFormula.BaseChangeCoherence` and the
proper unit class in `WeilConjectures.TraceFormula.Specialization.ComponentUnitClass`.
