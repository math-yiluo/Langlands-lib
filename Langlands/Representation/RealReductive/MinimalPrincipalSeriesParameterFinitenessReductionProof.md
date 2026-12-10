# Reduction of the minimal principal-series parameter count

`ParabolicPair.nontrivial_normalizedInductionSpace` extends the compact Levi
function \(m\mapsto \sigma(m^{-1})x\) to the maximal compact by Tietze extension,
where \(x\) is a nonzero vector in the finite-dimensional inducing space. The
compact averaging operator makes the extension covariant. The average at the
identity equals \(x\) by normalization of Haar measure. Haar measure on the
maximal compact is positive on open sets, so the resulting continuous function
is nonzero in \(L^2\). The compact smoothing lemma puts its \(L^2\) class in
the normalized induction space.

`minimalPrincipalSeriesParameterFinitenessReduction` uses density of the
Harish-Chandra vectors to obtain a nonzero Harish-Chandra space. Two actions
realizing this space agree on the Lie algebra, and evaluating their scalar
enveloping actions at a nonzero vector identifies the character supplied by
the induction formula with the prescribed one.

When the fibre is nonempty, one member gives a reference ambient parameter.
The induction formula expresses all parameters in the fibre as Weyl translates
of this reference. The split restriction fixes the exponent, and the inducing
Cartan restriction fixes the shifted inducing parameter. The mirror Verma
congruences for one fixed real-regular element then give equality of the inducing
central characters. Each Weyl label that occurs therefore has a fixed exponent
and a fixed compact inducing character.

Compact infinitesimal-character finiteness supplies a finite family for each
occurring Weyl label. The proof takes pairs of a Weyl label and a compact family
index and keeps those pairs realized by data in the prescribed character fibre.
Choosing one such datum for each pair and enumerating the pairs by `Fin` gives
the required representatives. This formalizes the parameter count in Wallach,
*Real Reductive Groups I* (1988), §3.5.8, printed pp. 89–90, and the final
paragraph of Theorem 5.5.6, printed pp. 155–156.
