# Common coordinates on the assigned row in case (4c)

`mixedCatalogCoordinates` proves `MixedCatalogCoordinatesStatement`. The two
smaller parameters in AGIKMS §7.6 use the same line $\rho_1$ with the two
lengths of the mixed block exchanged. The hatted block has lengths $(2x,2)$
and the unhatted block has lengths $(2,2x)$ (arXiv:2410.13504v3,
`2410.13504.tex`, lines 9814–9817 and 9837–9842). The proof assembles
coordinates for this construction from the comparison results assumed in
the statement.

Apply `MixedCatalogNamesStatement` with the tensor naming and parity
hypotheses, packet coordinates and ordinary determinant identities. This
chooses a single `I : MixedKeys.Names c` with its tensor trace formulas,
exchange `I.flip = M.exchange` and shape equations. Independently, the
indexed segment data allow `StarSegmentIndexStatement` to supply the unique
segment label $\delta$ satisfying `Z.Z.f δ = C.ρ` for the chain `C`.

For the original inducing key, `residualBound c.pres` and the ambient bound
in `c.inRange` give

$$
\deg(c.\mathrm{pres}.\mathrm{residual}) \leq \deg(c.\mathrm{key}) \leq \deg G.
$$

Together with co-temperedness at this key, the bound selects a source row of
`U`. The assignment hypothesis identifies it as assigned for `U.J`. Apply
`StarInfinitesimalStatement` at `c.mark` with this row, complete reducibility,
the common field condition `c.inRange.2` and the cuspidal trace for `U.J`.
This gives the infinitesimal comparison for the inducing factors.

`MixedScalar.Coordinates.ofLabels` now uses the row labels, the tensor
traces, the presentation of the original residual key and this comparison
to construct `D`. By definition `D.names` is `I` and `D.b` is $\delta$.
Thus the trace, exchange and shape equations apply directly to `D`. For any
label `b`, uniqueness gives `b = δ` from `Z.Z.f b = C.ρ`, and substitution
into the defining equation for $\delta$ proves the converse.

Finally apply `MixedKeysStatement` in case (4c) with the standard range and
these same names `I`. The identity on the label set fixes the chain label,
the GL label and every original label by definition. The resulting pair
therefore presents exactly `MixedShift.replacement c.X C id rfl rfl`, as
required. The conclusion makes no choice of packet members for this pair.
