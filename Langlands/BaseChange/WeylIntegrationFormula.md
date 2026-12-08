# Ordinary Weyl integration for `GL_n`

`Langlands.BaseChange.weylIntegrationFormula` proves
`WeylIntegrationFormulaStatement` for a nonarchimedean local field, an
arbitrary set of representatives of rational maximal tori, and arbitrary
Haar measures on the tori. It gives the measure decomposition underlying
Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ
en caractéristique non nulle* (2011), II.2.10, formula (2), printed
pp. 70–72 (PDF pp. 78–80).

For each torus \(T\), the proof obtains a compatible measure on \(T(F)\backslash
G(F)\) by Weil integration. The ambient Haar measure is right invariant by
unimodularity, and the torus Haar measure is right invariant by commutativity.
Second countability and local compactness give regularity of these Haar
measures. The compatible quotient measure and the torus measure pulled back
to the open regular subset are s-finite.

The proof applies `ordinaryWeylHaarLocalPushforwards` to those measures and
the absolute Weyl discriminant. The discriminant is locally constant and
positive on regular torus points. `ordinaryWeylIntegralDecomposition` then
supplies almost-everywhere integrability of the orbit functions, integrable
weighted inner integrals, and summability of their \(L^1\) norms over the
representative set. The fiber multiplicity in that decomposition yields
the reciprocal rational Weyl order.

At each regular point the centralizer equals the torus. Substitution along
this equality transports both measures, giving the same pushforward of the
centralizer Haar measure to \(G(F)\). On each quotient representative the
transported orbit function is \(x \mapsto f(x^{-1}\gamma x)\), so the
integrability clause and the inner integral transport together. All these
measure choices precede the choice of \(f\).

Extending by zero converts each regular torus integral and its \(L^1\) norm
to an integral over the full torus. The ambient regular set is conull by
`regularSemisimpleOpenConull`, so its integral equals the full Haar integral.
