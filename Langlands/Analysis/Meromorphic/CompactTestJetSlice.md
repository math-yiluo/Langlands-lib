# Smooth families of compactly supported jets

Let the two variable spaces be real normed spaces, and let the coefficient
space be normed over both \(\mathbb R\) and \(\mathbb C\), with commuting
scalar actions. Suppose a jointly real-smooth function on their product has
support in a fixed compact set in the second variable, with the first variable
ranging over an open set. `compactTestJetSlice` takes the finite jet in the
second variable. Its point evaluations recover the original slices on the
parameter domain.

For complete coefficients whose real action agrees with restriction of the
complex action, `contDiffOn_compactTestJetSlice` proves real smoothness in the
norm controlling all derivatives through the chosen order.

`compactTestJetSliceFinite` defines the same slice jet under joint regularity
through its order \(n\). On an open parameter domain, joint \(C^{m+n}\)
regularity gives \(C^m\) regularity in the order-\(n\) jet norm, as stated by
`contDiffOn_compactTestJetSliceFinite`. The smooth result applies this estimate
at each finite order.

The chain rule for the affine insertion of the second variable expresses each
partial iterated derivative as the corresponding joint derivative restricted to
second-variable directions. `CompactSliceSmoothness` gives smoothness of these
coordinates in the supremum norms on the compact support. Derivatives of a test
vanish off its support, so restriction to the compact set is an isometry on
`compactTestJetSpace`. Complete coefficients make this jet space complete, so
the isometric image is closed in the product of restriction spaces.
`ClosedSubmoduleSmoothness` gives smoothness into the image, and the inverse
isometry gives smoothness into the jet space.
