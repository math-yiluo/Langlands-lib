# Coefficient conjugation on the complex Levi Cartan centralizer

The map `complexLeviCartanConj` conjugates the complex coefficient of a unit in the complex Levi Cartan centralizer. The complex hull of the Levi is stable under coefficient conjugation, which fixes the embedded real Cartan directions.

Each diagonal coordinate of the conjugate is the complex conjugate of one fixed diagonal coordinate of the original unit. To find the corresponding coordinate, take a member of the joint eigenbasis whose conjugate has nonzero coefficient at the desired basis index. Such a member exists because the conjugated basis spans. Applying coefficient conjugation to the eigenvector equation and comparing the chosen coefficient gives the identity.

The theorem `exists_complexLeviCartanConjugation` composes these coordinate identities with the forward and inverse monomials from `ParabolicLeviCartanDiagonalImage`. This gives scalar conjugation followed by the monomial action of an integer matrix. Applying conjugation twice recovers each coordinate. Evaluating with one coordinate equal to \(2\) and the others equal to \(1\) shows that the matrix squares to the identity.
