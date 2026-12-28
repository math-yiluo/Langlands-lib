# Stable averaging over continuous twist classes

Let $G$ be a commutative group scheme of finite type over a finite field $k$, acting on a separated finite-type scheme $X$ over $k$. Write $P=G(\bar k)$, let $\sigma$ be geometric Frobenius on $P$ and $\tau$ its action on $X(\bar k)$. Use continuous cohomology of the discrete geometric point module with the smoothness instance as in `SchemeCocycle`. For each class $l\in H^1(k,P)$ choose a cocycle $z_l$ and write $p_l$ for its value at geometric Frobenius.

`TwistAverage.stable_over_classes` proves, with the prime and coefficient identification hypotheses of `StableTrace` and a finite enumeration of $H^1(k,P)$,
$$
 j(\operatorname{stableTrace}(G,X))=
 \frac{1}{|H^1(k,P)|}\sum_{l\in H^1(k,P)}
 \#\{x\in X(\bar k):p_l\cdot\tau(x)=x\}.
$$
The trace is the alternating compactly supported trace on translation invariants. The classes in this average are twists by geometric points of the acting group over the finite field. They are distinct in meaning from the character lattice cohomology over the global function field in the paired normalization.

## Argument

`translate` works for an arbitrary equivariant pair of automorphisms. Translation by $h$ sends the equation with twist $p$ to the equation with twist $h\sigma(h)^{-1}p$. Thus `card_congr` gives equality of counts for two representatives in the same group of coinvariants $P/(1-\sigma)P$, denoted by `Classes`.

The projection to these classes factors through the geometric component group. Indeed the Lang map is surjective on the neutral geometric points by `neutralPoint`, so the kernel of the component projection maps to the identity class. `classMap` is the resulting surjection. For a quasi-compact locally finite-type group the component group is finite by `pointComponents`. This proves finiteness of `Classes`. Evaluation at geometric Frobenius identifies continuous first cohomology with the torsion subgroup of `Classes` by `twistEvaluation`. Every element has finite order here, giving the full equivalence `classes_equiv`.

For any indexing of the coinvariants by a finite abelian group and any system of representatives, `counts_of_representatives` applies `card_congr` to lifts of components. `stable_of_representatives` then uses the quotient average in `StableTwistAverage`. Finally take the indexing given by the inverse of `classes_equiv`. Its cocycle evaluation formula ensures that the chosen $p_l$ represent precisely the requested classes. The trivial Fourier coefficient is the displayed average.
