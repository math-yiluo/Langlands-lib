# Finite vectors with a trivial tensor factor

`tensorTrivialEquiv` identifies the finite vectors in \(V\otimes M\) with
\(V_{\mathrm{fin}}\otimes M\) when the group acts trivially on \(M\).
Here finiteness means that the span of a vector's group orbit is
finite-dimensional. The equivalence is equivariant and sends a pure
tensor to the same tensor in \(V\otimes M\).

Tensoring with a fixed vector of \(M\) is an intertwiner, so it sends
finite vectors to finite vectors. This gives the forward map, which is
injective because the coefficient field makes tensoring exact. For
surjectivity, choose a basis of \(M\). Each coordinate in \(V\) of a
finite vector in \(V\otimes M\) is finite because coordinate extraction is
an intertwiner. A tensor has finite support in those coordinates, so
their tensor sum gives its preimage.
