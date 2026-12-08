# Weyl integration on an ordered slope saturation

Let \(F\) be a nonarchimedean local field with its valuation-induced topology.
Fix a block shape \(B\) and a set of representatives for Levi conjugacy of
rational maximal tori meeting the regular slope chamber in that Levi.
For each representative \(T\), use an s-finite quotient measure on \(T\backslash G\),
an s-finite measure on the regular points of \(T\), and a measurable density
positive almost everywhere for the latter measure. Assume that the weighted
products satisfy the ordinary local Weyl pushforward identities for the given
ambient measure.

`compactJacquetSlopeWeylIntegral` integrates a complex function integrable
on `compactJacquetSlopeSaturation B`. It expresses the integral there as
the sum, over the chosen tori, of the weighted quotient integrals over their
regular chamber points. The weight in each summand is the supplied density
divided by the order of the rational Weyl group of the torus in the Levi.
The quotient integrals exist almost everywhere in the chamber, the torus
integrands are integrable there, and the sum of their \(L^1\) norms is finite.

The proof uses the measurable inclusion of the chamber into the regular
torus points to identify the pushforward on the subspace with the pushforward
of a restricted measure. Restricting the weighted product to the chamber
restricts its torus factor. The pushforward equals the ambient restriction
to the torus orbit image times the Levi Weyl order. The images partition the
saturation into countably many disjoint open sets. Weighted Fubini gives
each iterated integral and bounds its \(L^1\) norm by the ambient integral
of the absolute value on that image.

This is the Weyl decomposition within one \(G\)-saturation of \(M_c^+\) in
the proof of Proposition 2.1 of Laurent Clozel, *The fundamental lemma for
stable base change*, Duke Mathematical Journal 61 (1990), §2.1, pp. 261–262.
