# Naturality of constant Hodge coordinates

Start with an abelian scheme over a field \(k\) of characteristic zero, a finite affine cover with an involutive chart index map compatible with inversion, and a complement of the first Hodge step in degree-one de Rham cohomology. For a compatible tower \(k\to R\to T\) with \(R,T\) local Artinian, the Hodge step and its complement give tensor coordinates on the constant schemes. In those coordinates, the comparison from direct to successive scalar extension agrees with scalar pullback in `constantHodgeCoordinates_scalar_comp`. The proof checks on pure tensors that it applies \(R\to T\) to their scalar entries and then uses additivity.

For a map of commutative rings carrying a source ideal into a target ideal, `scalarQuotientHom0_rationalBaseChange` compares rational homomorphisms lifted from the source ring along the two paths around the quotient square. The proof uses the composition comparisons and the equality of the base composites. For a trivial square-zero extension of \(k\) that is local Artinian, take a square-zero ideal in the extension and the compatible rational algebra structures. In the constant coordinates, the corrected action of a rational endomorphism on this reduction preserves the first summand. Its first-coordinate reduction for the square-zero extension is the field Hodge endomorphism. The proof uses the quotient comparison and checks the action on pure tensors of the first summand.

Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
14 March 2021 revision, Proposition 2.1.6.4, printed pp. 133–135
(PDF pp. 161–163), constructs corrected pullback on \(H^1_{\mathrm{dR}}\).
The cohomological Hodge sequence is (2.1.6.6) and its dual is the
homological sequence (2.1.6.7). Corollary 2.2.4.8(2), printed p. 157
(PDF p. 185), uses stability of the candidate homological Hodge summand
under the dual action as a lifting condition. Here the cohomological
preservation for the constant reference follows from the pure-tensor
calculation for the scalar extension of the rational endomorphism.
