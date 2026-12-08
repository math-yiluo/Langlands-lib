# Harris orbital measures on the zero group

`Langlands.RealReductive.Bridge.harrisOrbitalMeasureData` sends the Harris measure data
at `normalized σ γ` to ordinary orbital measure data on the zero group of
`harrisSimilitude D C`. The continuous group equivalence `normOneZeroGroupEquiv`
preserves the underlying real points. Its restriction to the centralizer and its
induced homeomorphism of left coset spaces push forward the centralizer and quotient
measures. The equivalences in `Langlands.BaseChange.TwistedOrbitalEquiv` are applied
with the identity twist. Haar invariance follows from the continuous group equivalence,
and `Langlands.QuotientIntegration.isCompatible_map_equiv` preserves the Weil quotient
integration formula.

`orbitalIntegralOn_harrisOrbitalMeasureData` applies the corresponding Bochner change
of variables. The value on every conjugate of the normalized point agrees under the
equivalence. In particular, the formula uses the specified Harris quotient measure and
holds for all its trace-density normalizations.
