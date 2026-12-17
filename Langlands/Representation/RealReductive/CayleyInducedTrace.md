# Comparing ordinary induced traces through the Levi characters

For a parabolic pair \(P\), `IsInducingCharacter` chooses a regular character of the coefficient on the norm-one subgroup of its zero Levi, for a Haar measure and trivial split character. `exists_isInducingCharacter` obtains one for basic data in an ambient group of inner type. The zero Levi is its own norm-one subgroup and its split component is trivial, so the split action condition in the regular character theorem holds.

`HasInducedCharacterSum` requires equality of the exponents on the ambient split Lie center and a choice of inducing characters whose induced densities satisfy

\[
  \Theta_{P,\rho,\nu}(g)=\sum_a\Theta_{Q_a,\sigma_a,\eta_a}(g)
\]

almost everywhere for the specified measure on the ambient norm-one subgroup. The density here is `ParabolicPair.inducedCharacter`, formed from the normalized contributions of the Levi conjugacy classes. The definition by itself imposes no irreducibility condition on the inductions.

For full real points, `hasGlobalCharacterSum_of_inducedCharacter_ae` turns the density identity for basic data into an ordinary character sum. On the split center the inverse of the action character is `inductionTestCharacter`, a continuous homomorphism obtained by exponentiating the negative of the induction parameter on the split coordinate. Evaluating on exponentials shows that every proposed term has the same action there. The split average of a global test therefore works simultaneously for all terms. For product Haar measure, `splitAverageTrace` and `inducedCharacterDistribution` give two traces for the averaged test. `hasTraceUnique` identifies the ordinary trace with the integral against the induced density. Each integral is absolutely convergent, so the finite sum commutes with integration.

For imaginary exponents and fine basic data on the right, `hasFineInductionSum_of_inducedCharacter_count` applies the ordinary character comparison of `CayleyCharacterCount`. It chooses a Haar measure on the split factor using the split product homeomorphism. If the dimension of the source commutant is at most the number of proposed terms, those terms are irreducible and give an orthogonal sum of precisely that dimension. `hasCayleyDecomposition_of_inducedCharacter_count` then uses `hasCayleyDecomposition_iff_exists_fineInductionSum` to include the singular coroot witnesses. The density identity and the upper bound are hypotheses.
