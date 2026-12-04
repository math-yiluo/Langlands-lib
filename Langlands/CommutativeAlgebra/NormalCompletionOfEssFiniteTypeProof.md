# Analytic normality over a complete Noetherian local base

`normalCompletionOfEssFiniteType` proves that a normal local algebra \(A\)
essentially of finite type over a complete Noetherian local ring \(R\) has normal
maximal-ideal completion. This is the normality ascent consequence of EGA
IV₂, Scholie 7.8.3(ii), (iii), and (v), pp. 214–215. The Lean proof uses the
G-ring property of the base. [EGA IV₂](https://www.numdam.org/item/PMIHES_1965__24__5_0/).

The proof applies `isGRing_of_isNoetherianRing_of_isAdicComplete` to \(R\).
Essential finite type presents \(A\) as a localization of a finite-type
\(R\)-subalgebra \(B\) of \(A\). The theorem `isGRing_of_finiteType` makes
\(B\) a G-ring. [Stacks 07PS](https://stacks.math.columbia.edu/tag/07PS),
[Stacks 07PV](https://stacks.math.columbia.edu/tag/07PV).

Write \(\mathfrak m\) for the maximal ideal of \(A\) and \(\mathfrak q\)
for its contraction in \(B\). The complement of \(\mathfrak m\) consists
of units, so \(A\) is its own localization at \(\mathfrak m\). Composing
localizations gives \(A \cong B_{\mathfrak q}\). The induced isomorphism
of maximal-ideal completions commutes with the canonical completion maps.
`RingHom.IsRegular.of_ringEquiv` therefore transports regularity of the
completion map of \(B_{\mathfrak q}\) to \(A \to \widehat A\).
[Stacks 07GH](https://stacks.math.columbia.edu/tag/07GH).

Essential finite type gives Noetherianity of \(A\) and
`AdicCompletion.isNoetherianRing` gives Noetherianity of \(\widehat A\).
Regularity of the completion map gives flatness and geometrically regular
fibres. For a fibre \(F\) over \(k=\kappa(\mathfrak p)\), the identity
extension \(k/k\) gives regularity of \(k \otimes_k F\), and
`Algebra.TensorProduct.lid` identifies this ring with \(F\).
`IsRegularRing.isNormalRing` makes \(F\) normal. Finally
`RingHom.normal_of_flat_normal_fibers` applies to the flat completion map
with normal source and normal fibres. Its primewise description of
normality is the one used by `IsNormalRing` in the statement.
[Stacks 0381](https://stacks.math.columbia.edu/tag/0381),
[Stacks 0567](https://stacks.math.columbia.edu/tag/0567),
[Stacks 0C22](https://stacks.math.columbia.edu/tag/0C22).
