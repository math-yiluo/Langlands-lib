# Reduction to inverse adjoint and the compact centralizer

The module works in `Langlands.RealReductive.TwistedWeyl`. For a Hermitian twist unit `j`
with `j² = 1`, right multiplication by `j` carries the twisted action to the action for
`κ(g) = (g*)⁻¹`. The equalities `twistedNorm_eq_compact`, `twistLinear_eq_compact` and
`twistedCentralizer_eq_compact` give the corresponding identifications of norms, real
linear operators and stabilizers. Regularity of the twisted norm is invariant under the
original action because the norm is equivariant for ordinary conjugation.

For a unitary point `u`, its norm for `κ` is `u²`. If `u²` is regular, every matrix that
commutes with `u²` is a polynomial in it by `regularMatrixCentralizerAlgebra`.
The resulting commutativity identifies the twisted centralizer with `U(n) ∩ C_G(u²)`.
It also allows the fixed-vector condition for `−κ.twistLinear u` to be expressed as
`X* = −X` and `X u² = u² X`. The proof squares the twist operator to obtain conjugation
by `u²`, then uses commutation with `u` to simplify the first twist equation.
The unitary group is compact by its embedding as the unitary matrices.

These are matrix identities for the compact twisted geometry used in the proof of
Clozel and Labesse, Théorème A.1.1, Astérisque 257 (1999), printed p. 121.
