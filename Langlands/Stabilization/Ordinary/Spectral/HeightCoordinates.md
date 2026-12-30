# Changing the representatives in height integration

This auxiliary argument for Arthur, *A stable trace formula I*, §3,
pp. 38–39 and §6, pp. 88–89, applies the local height decomposition to
the conditional comparison of weighted characters in (6.6).

Let \(N\) be the kernel of the joint height on a level domain. The label
of \(g\) is the coset \(Ng^{-1}\). The right coset relation shows that
\(g,h\) have the same label exactly when their heights agree at every
place. For such a pair, `offset` expresses \(g^{-1}h\) in the product
of the local height kernels. This operation is measurable on measurable
families, by continuity of the inverse coordinate map.

Given the level measures and a choice of Haar measure on each local
kernel, `slicing` chooses a measurable section and compatible sigma-finite
base measure using `exists_fibres` for a connected reductive group.
`Slicing.preserving` shows that this base measure works for every other
measurable section of the label map. Indeed, for the original section
\(s_0\) and the new one \(s\), the map
\[
 (x,y)\longmapsto (x,\mathrm{offset}(s_0(x),s(x))\,y)
\]
preserves product measure by left invariance in the second variable and
`MeasurePreserving.skew_product`. Following this map by the original
parametrization gives exactly the new one.

`FibreInversion.inversion_at_heights` applies `inversion_on_level` with
this identity on the represented inducing Levi. With a mixed level model,
a measurable section and `MatchesOnFibres` for this section and the chosen
base measure, it recovers the single ordinary coefficient row and equality
of endoscopic and invariant weighted characters on all ambient tests.
The density expansion and local and endoscopic matching within
`MatchesOnFibres` are still hypotheses.
