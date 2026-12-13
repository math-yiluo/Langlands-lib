# Series with stabilizing coefficients

The fractional-power construction of Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter II, §6, pp. 111–113 and Chapter III, §5.2, pp. 155–157 motivates taking sums whose terms can involve arbitrarily small positive exponents. The following algebraic device expresses coefficientwise stabilization within the Hahn series model.

Let $E$ be the $R$-subalgebra of sequences in $R$ that are eventually constant. `Family p R` is `C p E`. The support in the rational exponents is therefore reverse well ordered **uniformly** over the family. For prime $p$, both evaluation at $n$ and taking the eventual value give $R$-algebra homomorphisms from this ring to `C p R`, called `evaluate` and `limit`. For every fixed exponent the coefficients of the evaluations eventually equal the coefficient of the limit. The threshold may depend on the exponent. Agreement at every finite stage gives equality of the families by extensionality, first in the exponent and then in the sequence index.

If `limit p R x = 0`, each coefficient sequence is eventually zero. Its ordinary partial sums are therefore eventually constant. This gives `partialSums x` with the vanishing proof as a second argument. Its support is contained in the support of $x$, and its evaluation at $n$ is the sum of evaluations at indices $0$ through $n-1$.

In particular `moving` realizes a sequence $r_n X^{t_n}$ with strictly decreasing allowed exponents $t_n$. Their range is well ordered in the reverse order, and any fixed exponent occurs at most once, so the limit vanishes. The partial sums construction thus applies to these moving monomials.
