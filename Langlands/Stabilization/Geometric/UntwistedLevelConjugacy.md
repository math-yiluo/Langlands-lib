# Rational adjoint conjugacy of untwisted levels

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2 (`moeglin-waldspurger-2016-twisted-stabilization-2`), VI.5.2(1),
p. 694, compare choices of hyperspecial spaces up to the action of
\(G_{\rm AD}(F_v)\). VI.5.5, p. 697, singles out the case of the ordinary
group. The algebraic step here relates the formulation `AdjointConjugate`
in `Descent.ParameterReduction` to the action on the local group used for
Haar measures.

`Langlands.Stabilization.UntwistedLevelConjugacyStatement` takes a space
`B` over a characteristic-zero field \(k\) in `Type`, with connected
reductive group \(G\) and identity twist, and any adjoint quotient
\(p:G\to A\). Let \(U,U'\) be subsets of \(G(k)\). Suppose that some
\(g\in G(\bar k)\) satisfies
\(g\,\sigma(g)^{-1}\in Z(G(\bar k))\) for all \(\sigma\) and that the
twisted conjugation by \(g\) sends the extension of \(U\) onto that of
\(U'\). Then there is an \(m\in A(k)\) whose inner action sends \(U\)
onto \(U'\). This implication applies to the hyperspecial sets of
VI.1.1, p. 592, without using any topology.

The statement follows by descending the image of \(g\) in the quotient.
The conjugation convention in `TwistedSpace.conj` is \(x\mapsto g^{-1}xg\)
for the identity twist, so the inverse of the descended point acts in
the desired direction.
