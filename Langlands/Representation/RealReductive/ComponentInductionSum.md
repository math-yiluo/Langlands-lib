# Induction of the discrete series on the component zero Levi

Let \(P\) be a parabolic pair of a group \(G\) of inner type, \(M\) its zero Levi, and \(Q\) its component pair in \(G^\circ\). Write \(I_P\) and \(I_Q\) for normalized induction. Suppose \(\sigma\) is an irreducible discrete series of \(M\) and \(\nu\) is imaginary. `ParabolicPair.exists_componentInduction_sums` gives simultaneous finite orthogonal sums

\[
\sigma|_{M\cap G^\circ}=\bigoplus_a\tau_a,\qquad
I_Q(\tau_a,\nu)=\bigoplus_b\delta_{a,b},\qquad
I_P(\sigma,\nu)|_{G^\circ}=\bigoplus_{a,b}\delta_{a,b}.
\]

The \(\tau_a\) are unitary discrete series. The \(\delta_{a,b}\) are irreducible and their index sets may have different sizes for different \(a\). The decomposition retains all multiplicities.

The first splitting is `exists_discreteSeries_componentCoefficient`. For the second use `exists_isOrthogonalSumOf_normalizedInduction` on the connected group. The last splitting follows from `restrict_normalizedInduction_isOrthogonalSumOf`, which applies to any exponent and any given splittings of the indicated form with a unitary original coefficient. Indeed `componentInductionEquiv` identifies the restricted induction with induction of the restricted coefficient. `normalizedInduction_orthogonalSum` splits this into the induced blocks. The general Hilbert space lemma `isOrthogonalSumOf_sigma_of_equiv` composes the inclusions with the inverse isometry. Within one block orthogonality follows from isometry, and between blocks it follows from the outer splitting. Surjectivity follows by choosing preimages in the outer sum and then within each block, using the formula for summation over a dependent pair.

## Application to limits

`HasComponentLimitSums` asks for each irreducible unitary discrete series with an equivariant isometric inclusion into the restricted coefficient to have induction on \(G^\circ\) splitting into a finite family of limits in the coefficient universe. All reflections at singular roots of their parameters must be unrealized in \(G\), as in `IsFineComponentLimit`. This additional condition concerns the nature of the summands and does not follow from finite length alone.

With this hypothesis, choose the limit sums for the actual coefficient inclusions and use the same dependent pair decomposition. `exists_fineInductionSum_of_componentLimits` then supplies the fine induction sum on \(G\). For full real points, `hasCayleyDecomposition_iff_exists_fineInductionSum` supplies the required singular coroot data.
