# The building of a Weil restriction

`weilRestrictionBuilding` proves `WeilRestrictionBuildingStatement`, the
normalized comparison in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Proposition 9.11.1(1), printed pp. 385–386. The proof uses the
uniqueness of the full compatible apartment class from KP Proposition 6.2.6
and the description of the reduced building as an apartment quotient in
KP §7.6. For the normalization and the authors' corrections of 1 November
2024, see [the statement](WeilRestriction.md).

Write \(H=R_{l/k}(G)\), and let \(\theta:H(k)\to G(l)\) be the rational
point equivalence. Evaluation takes the base change of the chosen maximal
split torus \(S\) of \(H\) to a maximal split torus of \(G\). Choose \(t\in
G(l)\) conjugating that torus to the assigned torus of \(G\), with torus
isomorphism \(\sigma\). Transport the assigned apartment of \(G\) back
along these isomorphisms. Pull the resulting valuations back along Weil
evaluation, dividing finite depths by \(e\) and fixing the infinite depth.
The centralizer and split-torus compatibility lemmas show that the pulled
back class uses the normalized valuation of \(k\). Apartment uniqueness
identifies it with the assigned class for \(S\).

The rescaled apartment equivalence and \(\theta\) match the normalizer
actions and sharp fixers, giving the equivalence on reduced building
quotients. The affine-root values multiply by the positive number \(e\),
so the signs defining the full facets are preserved. Transport to the
assigned apartment of \(G\) and act on its building by \(t^{-1}\). The
resulting chart over \(g\in H(k)\) has label \(\theta(g)t^{-1}\), which gives
equivariance and the required torus square by naturality of Weil evaluation
under conjugation. The affine derivative on quotient representatives is
\(e\) times cocharacter base change followed by the cocharacter map of
\(\sigma\). The proof uses the compatibility supplied in the
valuation-building data of the published statement.
