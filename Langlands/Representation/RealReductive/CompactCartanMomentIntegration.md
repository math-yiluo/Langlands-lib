# The compact Cartan moment in Weyl integration

The definition `cartanMoment` integrates over the whole norm-one group inside a compact Cartan integral. Weyl integration instead uses a quotient for the inner integral. This module compares the two normalizations for connected $G$ on a full slice $R.\mathrm{zeroGroup}=G$.

For a compact Cartan subalgebra $\mathfrak t$, `compactCartanInclusionEquiv` identifies the compact Cartan subgroup $T$ with the Cartan subgroup $H$ inside the norm-one group. Connectedness makes the identity component condition in $T$ automatic. By `compactCartanExponential`, every element of $H$ is an exponential from $\mathfrak t$. The adjoint action of $H$ fixes that subalgebra pointwise, so $H$ is abelian.

Take probability Haar measure $\tau$ on $T$ and use its pushforward on $H$. For any compatible quotient measure on $H\backslash G$, the constant function one is a normalizing function. Thus `IsCompatible.integral_descend_eq` identifies the orbital integral at $t$ with the full integral of $x\mapsto f(x^{-1}tx)$ for continuous $f$. Changing variables along the subgroup equivalence gives `cartanMoment_eq_quotient`. The discriminant vanishes at singular elements, so the integral on $H$ needs no regularity restriction. This comparison allows any function $\Theta$ on the norm-one group.

Assume in addition `R.IsConnectedRealPoints`, let $\Theta$ be a regular character function with continuous split character, and suppose $f\Theta$ is integrable for the given Haar measure $\mu$. Write $U$ for the conjugates of the regular elements in $H$. Then `setIntegral_cartanRegularConjugates_eq_inv_mul_cartanMoment` gives

$$
\int_U f(g)\Theta(g)\,d\mu(g)
= |W(G,H)|^{-1}\,\mathrm{cartanMoment}(f,\Theta).
$$

Here the order is `Nat.card (R.cartanWeylGroup 𝔱)`. The proof obtains a compatible quotient measure by `compatibleMeasureExists`, applies `setIntegral_cartanRegularConjugates_mul_regularCharacter`, and substitutes the preceding comparison. Extending the formula to a whole-group pairing would also require vanishing of the contribution outside $U$.
