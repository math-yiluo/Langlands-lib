# The weight and sign of a leading orbit entry

`orbitProducts` proves `OrbitProductsStatement`. The calculation follows the order on exponent norms and Levi dimensions in Arthur, *The endoscopic classification of representations*, §3.5, pp. 157, 159–162, and the observation on p. 164 concerning the distinguished place.

For each row $l$, the first term identifies the norm of the leading orbit with that of its leading standard module. Its dimension is the prescribed leading dimension. Applying the identity case of the pairing to this term shows that the leading orbit has trivial $R$-element.

For a nonzero term, both the standard character coefficient and the pairing are nonzero. The pairing gives the norm of the orbit. If the standard module differs from the leading one, its norm is strictly smaller. Otherwise the dimension bound on the pairing gives the second inequality. Equality of dimensions forces a positive pairing, and the standard coefficient is then one. This proves `term_order`.

Now restrict to the orbit of a chosen index $i$. Each nonzero summand forces the weight at $i$ to be at most the weight at $l$ in the lexicographic order with reversed second coordinate. At equal weights the summand is positive, since the counting constant is positive. A nonzero sum has some nonzero summand, so the order also holds for the entry. At equal weights one nonzero summand suffices for strict positivity of the sum. For the diagonal entry the first term supplies it.

Use a probe of size one and coefficient one at each specified test. The block format uses natural numbers for terms. Inject the finite set of pairs $(i,l)$ into the natural numbers and decode by a left inverse. In row $i$ take the codes of all pairs $(i,l)$ with source $l$. The sum restricted to a particular source has exactly one term, whose value is the assumed product of entries times the multiplicity. This proves the entry formula. The local calculation gives the diagonal and the required inequalities at every place. To define probes on the whole index type, map indices outside the set to a fixed element of the nonempty set.

The supplementary construction retains these data and adds the given local and complementary factors to each probe. A nontrivial orbit cannot equal the leading orbit at the distinguished place. In either case of the supplementary row hypothesis the local value is therefore zero, so multiplication by any function of the complementary factor still gives zero.
