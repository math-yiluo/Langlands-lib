# Strict annihilating polynomials from centered cuspidal words

The predicate `HasStrictAnnihilator T` says that a complex linear endomorphism `T` is annihilated by one monic polynomial all of whose roots have norm below one. `HasStrictAnnihilator.hasStrictLocalSpectrum` shows that it implies the vectorwise condition `HasStrictLocalSpectrum` of the covered Casselman criterion in `KPCasselmanSufficiencyStatement`: the same polynomial works at every vector.

`hasStrictAnnihilator_of_strict_gradedScalars` concerns an element `z` that acts by the scalar `c i` on the `i`-th graded quotient of a finite filtration. The product of the linear factors \(X-c_i\) annihilates the action of `z` (`CentralEigenspaceSplitting.aeval_prod_eq_zero`). This product is monic, and its roots are the scalars `c i`. Hence if all \(\lVert c_i\rVert<1\), the action of `z` has a strict annihilator.

`hasStrictAnnihilator_of_comparison_prefix` applies this to the comparison shuffles of `KPReducibilityComparisonProfiles`. Let \(k<a<k+1\), \(0<b<1\) and \(0<j<k+2\). Suppose each graded scalar has norm \(b^{S}\), where \(S\) is the sum of the first \(j\) centered labels of the word `reducibilityComparisonWord k a`, rearranged by some comparison shuffle. Such centered prefix sums are positive by `sum_reducibilityComparisonWord_centered_prefix_pos`, so the scalars have norm below one and the action of `z` has a strict annihilator.

`sum_descendingWord_centered_prefix_pos` is the corresponding estimate for the descending string \(m-1,\dots,0\). For a nonempty proper prefix of length \(j\), the sum of its centered labels is \(j(m-j)/2>0\).

These positivity estimates are the ones behind the Jacquet module tests in the proof of Lapid and Mínguez with Tadić, Lemma A.3, manuscript pp. 46–47.
