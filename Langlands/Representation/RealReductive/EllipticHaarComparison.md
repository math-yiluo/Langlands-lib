# Local exponential and quotient measure comparisons

These two measure lemmas give the normalization steps for the translated
version of the estimate in Wallach, *Real Reductive Groups I* (1988),
§§7.4.3–5, pp. 244–247.

For `exists_translated_exp_bound`, let \(U\) be the open unit ball and \(V\)
the closed ball of radius two. For every \(a\in U\), translation by \(a\)
sends \(V\) onto a set containing \(U\). Additive invariance therefore bounds
the integral on \(U\) of \(F(x e(Y))\) by the integral on \(V\) of
\(F(x e(a)e(Y))\). Average this inequality over \(e(a)\in e(U)\), a nonempty
open set of positive Haar measure. Tonelli and two-sided Haar invariance
bound the result by the integral of \(F\) on the group times the ratio of the
mass of \(V\) to the mass of \(e(U)\). This argument allows a kernel for the
open exponential homomorphism.

For `lintegral_compact_quotient`, apply the nonnegative Weil integration
formula to the pullback of a quotient function. It is constant along each
fibre. Integrating out the compact subgroup contributes its total mass,
which is positive and finite.
