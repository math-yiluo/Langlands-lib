# From the mass of a twist class to its fixed points

Let $G$ be a finite type commutative group scheme acting on a finite type scheme $X$ over a finite field $k$. Write $\sigma$ and $\tau$ for geometric Frobenius on their geometric points. Fix a group isomorphism from the coinvariants of $G(\bar k)$ under $\sigma$ to a finite abelian group $S$ written additively. Denote the resulting quotient map by $p$.

An object of `SchemeTwists` consists of $x$ and $z$ with $z\tau(x)=x$. A change of trivialization multiplies $z$ by $g\sigma(g)^{-1}$. Thus `indexWeight`, which assigns $p(z)$ to the object, is invariant along all arrows. The mass `classMass` at $l\in S$ is the groupoid cardinality with the indicator weight of $p(z)=l$. Each isomorphism class contributes the reciprocal of its automorphism order when the indicator is one.

## Normalization

For $n=\#G^\circ(k)$, `fixed_card` gives
\[
 \#\{x\in X(\bar k):z\tau(x)=x\}= |S|\,n\,\operatorname{classMass}(p(z)).
\]
This is derived from the character form of `schemeAverage` in the counting library. Choose one representative for each class and denote the corresponding fixed-point count by $f(l)$. By `card_congr` the choice does not affect the count. The class map factors through the geometric component group by `classMap`, and that map to the coinvariants is surjective.

For each additive character $\psi$ of $S$, pull $l\mapsto\psi(-l)$ back to the component group. This character is Frobenius invariant. Use `counts_of_representatives` in the scheme average and apply `quotient` to replace averaging over components by averaging over $S$. The resulting identity is
\[
 \frac{1}{|S|}\sum_{l\in S}\psi(-l) f(l)
 = n\sum_{[c]}\frac{\psi(-p(z_c))}{|\operatorname{Aut}(c)|}.
\]
Here $[c]$ runs through the isomorphism classes of the full groupoid. The proof of `invert` applies finite Fourier inversion on the left and interchanges finite sums on the right. For a fixed object, the character sum evaluated at $l-p(z_c)$ is $|S|$ when the two indices agree and zero otherwise. This proves the formula, including at an empty class.

## A common decomposition

Suppose a single equivalence presents the full groupoid as
\[
 \operatorname{Discrete}\left(\coprod_{l\in S} U_l\right)\times D
\]
with first index equal to `indexWeight`, each $U_l$ finite and $D$ a finite groupoid. Then `classMass_of_labels` gives $\operatorname{classMass}(l)=|U_l|\,\operatorname{stableCard}(D)$. The indicator is the pullback of the product of the discrete indicator and the constant unit weight. Transport weighted cardinality through the equivalence and apply the product formula. The discrete calculation uses the labels themselves as representatives with trivial automorphisms. The same calculations give `stableCard_discrete` and `stableCard_product` for constant weights.
