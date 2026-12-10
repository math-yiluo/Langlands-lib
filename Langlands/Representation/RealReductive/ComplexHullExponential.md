# Exponentials in the complex hull

For a linear real reductive group \(R\) in the units of \(A\),
`complexLieToAmbient` is the injection of \(\mathfrak g_{\mathbb C}\)
into \(\mathbb C\otimes_{\mathbb R} A\). The complex exponential
`complexExp` maps a vector of \(\mathfrak g_{\mathbb C}\) to a unit
of that ambient algebra.

For a real Lie algebra vector the ambient exponential is the image of
its exponential in \(G\). The exponential in \(G\) lies in the identity
component, and the continuous map to the real hull sends it into the
identity component of the hull. Its image in the complexification lies
in the complex hull by the defining vanishing ideal. The complex hull's
Lie submodule is closed under complex scalar multiplication by the
identity theorem on complex lines. The tensor-product inclusion thus
sends the entire complexified Lie algebra into this submodule, giving
`complexExp_mem_complexHull`.

`complexLieToAmbient_expAd` gives the conjugation action on the ambient
image of the Lie algebra. `complexExp_expAd` applies the compatibility of
the ambient algebra exponential with conjugation by a unit to that
identity. The file also establishes compatibility with coefficient
conjugation on pure tensors, negation, and addition of commuting Lie
vectors. The construction uses the finite-dimensional norm, Zariski
closure, and adjoint-exponential comparison in `InnerTypeConnectedProof`.
