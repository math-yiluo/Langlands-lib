# The type D alternant for the oriented class sum

Fix a chamber $C$ with increasing weights $k_j$ and a signed permutation $a$. The numerator `C.parityAlternant a t` is

$$
 A_a(t)=\sum_{b\, :\, \operatorname{flips}(b)=\operatorname{flips}(a)}
  \operatorname{sgn}(\sigma_b)\prod_j (b\cdot t)_j^{k_j},
$$

where $\sigma_b$ is the underlying permutation and $b\cdot t$ means `act b t` of `ProductRealCartan`. This is a sum over a single coset of the even signed permutations.

Let the discrete data match an orthogonal section $\varphi$ and suppose that the exponent of $a$ belongs to its oriented spectrum. Suppose also `IsConnectedRealPoints` and a compact Cartan with a positive system and independent frame forms. Then `Frame.orientedSum_eq_alternant` expresses the signed Fourier sum on the rho cover as $a_F(y)q A_a(t)$, where $t$ is the coordinate list of the projection of $y$, $a_F$ is `Frame.coverFactor` and $q$ is `identityComponentCartanNumeratorSign P P hc`. Indeed `OrientedSpectrum.moveEquiv` reindexes the spectrum by the indicated coset without repetitions, including when a zero weight makes both parities possible. `Frame.parameterSign_exponent` supplies the signature because matching forces even degree. Reindexing the weight monomial by $\sigma_b$ and applying `Frame.weightLift_values` gives the remaining factors.

For a connected Cartan, `Frame.classSum_eq_alternant` proves that at a regular Cartan point the sum of the regular characters, one for each equivalence class in `Frame.OrientedClasses`, equals

$$
  q A_a(t)/\operatorname{denominator}(t).
$$

Lift to the cover and use `Frame.classSum_eq_signed` in `ProductRealAbsolute`. By `Frame.weylDenominator_values` the cover factor occurs on both sides and cancels. The coordinate denominator is nonzero by `Frame.denominator_values_ne`. The classes are the discrete series selected by the occurrence condition defining the oriented family. This calculation does not identify that family with a Langlands packet.
