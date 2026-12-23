# Transporting a pointwise bound by extension of scalars

`isLE_pull_push_of_extendScalars` transports an ordinary cohomological bound for
\(s^*Rf_*\) along a map of commutative condensed rings. Assume that extension
of scalars is exact on each scheme and that its comparison with direct image
along \(f\) is invertible on bounded below complexes. Suppose that for the
original coefficients every bounded constructible complex in degrees at most
\(b\) has image in degrees at most \(c\). The same conclusion holds for a
bounded constructible complex \(N\) with the new coefficients in degrees at
most \(b\), provided it comes by extension of scalars from a bounded
constructible complex \(K\).

This is a pointwise variant of the coefficient argument in
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProperLowerStarAmplitude`.
Write \(F\) for extension of scalars. The upper bound on \(N\) need not have
been given on \(K\). The private lemma `truncateModel` replaces \(K\) by
\(M=\tau_{\le b}K\). It retains bounded constructible cohomology, and
\(FM\simeq\tau_{\le b}FK\simeq\tau_{\le b}N\simeq N\) by exactness.
The comparison with pullback and the direct image comparison on \(M\) give
\[
 F(s^*Rf_*M) \simeq s^* F(Rf_*M) \simeq s^*Rf_*(FM) \simeq s^*Rf_*N.
\]
Exactness preserves the bound on the left. This argument does not require
faithfulness of extension of scalars. The local module category instances use
the canonical structures of `CategoryTheory.Mod`, following the dependency's
`NativeProperScalarMateData` module.
