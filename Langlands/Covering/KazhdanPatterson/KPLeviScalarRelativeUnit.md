# Block scalars and normalized unit orbital integrals

Let \(M\) be a standard block Levi in \(G=\mathrm{GL}_r(F)\) with embedding \(\iota\), and let \(K=\mathrm{GL}_r(\mathcal O_F)\). For \(d\in M\) and a scalar matrix \(s_i=z_i I\) in the integral subgroup of each block, suppose that \(x=\iota(d)\) and \(y=\iota(sd)\) are both regular semisimple. Write \(\Delta\) for `kpWeylDiscriminantFactor`. Then `kpLeviScalarRelativeUnit` gives
\[
  \Delta(x) O_x(1_K)=\Delta(y) O_y(1_K)
\]
for every common centralizer and regular right-invariant measure on its left quotient as in `RelativeUnitComparison`. The weight is trivial. This is the ordinary comparison needed for split finite-order parts in the reduction of Kazhdan–Patterson (1986), Corollary 5.4.

The proof uses `BaseChange.nonarchimedeanParabolicOrbitalDescent` twice. Haar measure on the ambient group gives \(K\) volume one. Pulling Haar measure on the ambient centralizer back through `BaseChange.leviCentralizerEquiv` supplies a compatible measure on the Levi centralizer. Since \(s\) is central in \(M\), the same Levi centralizer and quotient measure work for both descents. The hypothesis on the ambient centralizers allows us to use the same ambient measures too.

`BaseChange.normalizedParabolicConstantTerm_unit` gives the indicator of the integral Levi subgroup. `BaseChange.weylDiscriminant_leviEmbedding` separates off the relative discriminant appearing in descent, leaving the square root of the absolute value of the product of the block discriminants. Each of these discriminants is unchanged under scalar multiplication. Membership of a conjugate in the integral Levi subgroup is likewise unchanged because each scalar belongs to its block's integral subgroup. This proves equality for the compatible quotient measure. The zero measure case is immediate, and uniqueness up to a positive multiple gives the result for all other regular right-invariant measures.
