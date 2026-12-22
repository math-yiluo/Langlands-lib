# Lifting classes to reductions

The local lifting argument for the comparison in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§4.8.2 and 4.9.1–4.9.3, uses
two properties of the sheaf of unframed classes. All covers here are
fppf covers of the parameter scheme.

For a point of an unframed model, `cover_of_realize` uses local
surjectivity of the classifying map to obtain an actual bundle locally.
For a bundle of trivial class, `cover_of_trivial` compares its class
with that of the trivial bundle. Local injectivity supplies a covering
equalizer sieve. On that sieve an isomorphism with the trivial bundle
transports the unit to a section.

Let \(j:J\to K\) be the change of group. For a point in the ordinary
kernel, first realize its \(J\)-class by a bundle, then choose an
extension to \(K\). Compatibility of the extension map makes the
extended class trivial. After another covering, a section trivializes
the extension. Composing with the map of torsors gives an equivariant
map to \(K\) for the action through \(j\), as checked by `of_section`.
This is a reduction whose underlying class gives the prescribed point.
`forget_locallySurjective` expresses the result for the homomorphism
from the group representing reductions to the ordinary kernel.
