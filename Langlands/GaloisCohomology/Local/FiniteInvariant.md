# The local invariant on a finite Galois extension

Let \(F\) be a nonarchimedean local field, \(E/F\) finite Galois and
\(K\) a separable closure of \(F\) containing \(E\). The fields are
in a common universe. No unramifiedness or characteristic assumption
is imposed on this tower.

`Langlands.GaloisCohomology.Local.finiteInvariant F E K` is the composite
\[
 H^2(\operatorname{Gal}(E/F),E^\times)
 \xrightarrow{\mathrm{inf}}
 H^2_{\mathrm{cts}}(\operatorname{Gal}(K/F),K^\times)
 \xrightarrow{\operatorname{inv}_F}\mathbb Q/\mathbb Z .
\]
`BrauerComparison.relativeToContinuous` includes the units and pulls
cochains back along restriction of automorphisms. The inverse of
`unitsModuleContinuousEquiv` transfers the result to the complex used
by `Local.invariant`. In particular the construction fixes the invariant
on the given tower.

`FiniteInvariantStatement` asserts injectivity and identifies the image
with the subgroup killed by \(n=[E:F]\). It gives a unique fundamental
class, characterized by `IsFiniteFundamentalClass` through the value
\(1/n\bmod\mathbb Z\). It also asserts that restriction from \(F\) to
an intermediate field \(L\) multiplies the invariant by \([L:F]\).
The restriction clause uses compatible algebra structures in the tower,
a local field structure on \(L\) extending the valuation on \(F\),
continuity of \(F\to L\), and the same \(K\) as separable closure of
\(L\). The extension \(L/F\) need not be Galois.

This is a finite relative form of the absolute invariant and its
restriction law `invariant_unitsRestriction` in
`Langlands.GaloisCohomology.Local.Invariant`. The mathematical derivation
uses Hilbert 90 for \(K/E\) and inflation–restriction in degree two.
Inflation identifies the relative group with the kernel of restriction
to \(E\). Under the absolute invariant that kernel is the kernel of
multiplication by \(n\), giving the indicated normalization. Compatibility
of inflation with change of base gives the restriction law for \(L\).
The module states the result.
