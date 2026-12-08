# The Weyl action on standard Borel parameters

For \(\mathrm{GL}_r\) over a number field \(K\), the standard Borel Levi is the
diagonal torus. Its actual group-scheme torus inclusion is an isomorphism by
the minimal Levi comparison for a maximal split torus that is a maximal
torus. The multiplication of the Levi and unipotent radical gives
`kpBorelLeviProjection`, a retraction of the Levi inclusion.

The permutation matrix \(P_s\) conjugates the diagonal torus by permuting
coordinates. Transporting its inverse conjugation to the standard Levi
defines `kpBorelLeviWeylMap` and verifies `IsWeylConjugation` for the
permutation point. This is the conjugation used in the parameter formula
of Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
§§2.1–2.2.

To compute the pullback on Borel characters, restrict to the diagonal
torus, where characters have integer coordinate vectors. The determinant
of the \(i\)-th singleton block restricts to the \(i\)-th coordinate
character. Pullback by the inverse Levi conjugation sends that character
to the \(s(i)\)-th coordinate character. Injectivity of restriction gives
the same equality in the Borel character lattice. Extending scalars to
\(\mathbb C\) and reindexing the sum proves `weylParameter_kpBorelParameter`
with coordinates \((s\nu)_i=\nu_{s^{-1}(i)}\).
