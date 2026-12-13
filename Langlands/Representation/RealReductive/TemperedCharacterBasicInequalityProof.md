# The basic inequality for tempered characters

`temperedCharacterBasicInequality` proves `TemperedCharacterBasicInequalityStatement` for a real reductive group of inner type with $^0G=G$. For the regular character function $\Theta$ of an irreducible tempered representation with trivial split character, there are $C,d\ge 0$ such that at every regular $g\in{}^0G$,
$$
 |D(g)|^{1/2}|\Theta(g)|\le C(1+\sigma(g))^d,
$$
where $D$ is the Weyl discriminant and $\sigma$ is Cartan length. The representation space has its own universe parameter. The estimate is the basic inequality discussed in Wallach, *Real Reductive Groups I* (1988), §§8.5.3 and 8.6.1–3. The proof here uses local tests and analytic continuation on Cartan slices.

## Reduction to Cartan subgroups

Transport the character to $G$ by the inverse of `fullSliceEquiv`. Temperedness gives unitarity on the full group. Every vector in the split Lie component exponentiates into $^0G$, so `eq_zero_of_mem_lieSplitComponent_of_exp_mem` makes this component zero. Conjugation preserves the discriminant and hence regularity. Applying `fullSliceCharacter_conj` gives conjugation invariance of the transported character at regular points.

Thus `exists_polynomialBound_of_thetaStableCartan` reduces the assertion to a polynomial bound on the regular elements fixing each θ-stable Cartan subalgebra pointwise. It uses a finite collection of such Cartans and controls the length of the chosen conjugates. For a fixed Cartan the complex slice Cartan is split. Choose a weight basis, a real regular element and a sorted weight basis for that element.

## The local estimates

Choose Iwasawa coordinates $d_I$. By `IsTempered.hasSphericalTestBound_full`, a common lower bound for the real part of a rotated character on a two-sided neighborhood of a point $h$ is at most a constant times $\Xi_{d_I}(h)$. This uses the tempered coefficient estimate on compact averages of smoothed traces. For Cartan elements whose negative-letter eigenvalues satisfy $|1-a_i|\ge\delta(1+|a_i|)$, `exists_cartanSlice_testBound` converts this to the slice test by uniform local conjugation and the character invariance just proved. The required polynomial majorant for $|D|^{1/2}\Xi_{d_I}$ is `IwasawaCoordinates.sphericalXi_discriminant`.

For this fixed choice of Cartan and bases, `exists_analyticSpace_fullSliceCharacter` supplies one finite-dimensional space of real analytic functions. Each regular Cartan element $g$ has a numerator in that space which agrees along regular segments with
$$
 y\longmapsto e^{\rho(y)}\prod_i(1-a_i(g\exp y))\,\Theta(g\exp y),
$$
using the transported character. Here $\rho$ is the restriction of the form from the weight basis. The common space comes from the Cartan radial equations.

These are precisely the inputs to `polynomialBound_of_cartanSlice_test`. In that argument a hypothetical sequence violating the bound admits a common shift along an ultrafilter. Simultaneous Cartan logarithms permit shifts along regular segments even for roots approaching a wall. Compactness of normalized analytic numerators and analytic uniqueness give a persistent rotated lower bound near a shift where the eigenvalues are uniformly separated from one. The slice test controls it, and the discriminant product formula cancels the variable factor from the absolute eigenvalues. Translation by the fixed shift changes one plus Cartan length by at most a constant factor. The resulting bound contradicts the choice of sequence. Finally the global bound on $G$ pulls back to $^0G$ by the inverse identity of `fullSliceEquiv`.
