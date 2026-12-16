# Continuous torus classes from a finite Galois splitting field

Let \(T\) be a torus over a field \(F\), \(E/F\) a finite Galois
splitting field, and \(K/F\) a separable closure containing \(E\), all
in one universe. `TorusSplittingStatement` asserts that there is a unique
group isomorphism
\[
 H^1(\operatorname{Gal}(E/F),E^\times\otimes X_*(T_E))
 \longrightarrow
 H^1_{\mathrm{cts}}(\operatorname{Gal}(K/F),T(K))
\]
with the representative formula of `IsSplittingMap`.

On the left `TensorH1` uses the diagonal action and writes ordinary
additive first cohomology multiplicatively. On the right `TorusH1`
uses the classes admitting locally constant representatives, with
`continuousH1CommGroup`. For every tensor cocycle \(z\), the comparison
takes its class to the class of
\[
   \sigma\longmapsto
    \iota_{E,K}\bigl(\operatorname{ev}(z(\sigma|_E))\bigr).
\]
Here `TorusPointsTensorGalois.coefficientEvaluation` evaluates a pure
tensor \(u\otimes\lambda\) at \(\lambda(u)\) and
`GaloisPoint.relativeExtend` extends the resulting \(E\)-point to \(K\).
The formula includes local constancy and uses the original affine points.

This comparison reduces the torus cohomology of Ngô §1.6.1 to a finite
group calculation. Its mathematical basis is the equivariant tensor
isomorphism `TorusPointsTensorGalois.tensorPointIso` over a splitting
field and inflation–restriction. Indeed, Hilbert 90 applied coordinatewise
over \(E\) makes the restriction to \(\operatorname{Gal}(K/E)\) trivial
in cohomology. After a change of representative, the cocycle descends
to \(\operatorname{Gal}(E/F)\) with values in \(T(E)\), and an element
relating two inflated cocycles is itself fixed by
\(\operatorname{Gal}(K/E)\). The statement includes no restriction on
characteristic or ramification.
