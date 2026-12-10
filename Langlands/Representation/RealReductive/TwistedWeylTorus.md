# The compact torus and its extension

For `a ∈ U(n)` with `a²` regular, `squareTorus a` is `U(n) ∩ C_G(a²)` and contains `a`.
It is compact and abelian by the compact centralizer identities. At every point `t` of
this torus with `t²` regular, the inverse-adjoint twisted centralizer is again
`squareTorus a`. The unitary Lie algebra is the skew-adjoint subspace, and the torus Lie
algebra consists of its elements commuting with `a²`. The exponential respects these
conditions. The proofs use the local exponential inverse to recover the conditions
from a sufficiently small unitary or torus element.

Since inverse adjoint fixes the torus pointwise, `torusInExtension` is the union of an
even copy and an odd copy of the torus and is compact abelian. To compute the centralizer
of an odd point, the proof compares the two products using the extension multiplication
rules. Either parity imposes the same twisted centralizer condition in `GL_n(ℂ)`.
The regularity of `t²` makes this centralizer exactly `torusInExtension`.
The Lie algebra of the lifted torus is the corresponding restriction of the real graph
map, as is verified using the block projection of the exponential near the identity.

The compact torus and centralizer here give the particular stabilizer for the change
of variables of Clozel and Labesse, Théorème A.1.1, printed p. 121.
