# Induced character-twisting operators and their finite trace expansions

Let \(P\) be a subgroup of \(G\), \(p:P\to M\), and \(\Xi\) a representation of \(M\).
Let \(\chi:G\to\mathbf C^\times\) have open kernel. A linear automorphism \(B\) with
\(\Xi(p(x))B=\chi(x)B\Xi(p(x))\) for \(x\in P\) gives the isomorphism
\(\chi|_P\otimes(\Xi\circ p)\simeq\Xi\circ p\). The definition
`inducedCharacterTwistEquiv` uses smooth induction's character-twist equivalence followed
by the equivalence induced by \(B\). On a section \(v\) it sends \(v(g)\) to
\(\chi(g)B(v(g))\), as expressed by `eval_inducedCharacterTwistEquiv`.

The trace calculation assumes \(G\) is locally compact Hausdorff and totally disconnected,
with a left-invariant Borel measure finite on compact sets. It also assumes \(P\) is closed
with compact \(P\backslash G\), \(p\) is continuous, and \(\Xi\circ p\) is admissible.
For a fixed test function \(f\), `exists_inducedCharacterTwistedDistribution_coefficients`
chooses finitely supported coefficients on \(M\). For each unramified \(\psi\) for which
the induction of \((\psi\otimes\Xi)\circ p\) is admissible, its twisted trace evaluated at
\(f\) is the corresponding linear combination of \(\psi(m)\). This assertion takes a
linear operator on the induction satisfying the section formula, with \(B\) a linear
endomorphism.

The proof intersects a compact open level of bi-invariance of \(f\) with \(\ker\chi\).
On the resulting fixed space, a finite double-coset transversal gives a product of
stabilizer fixed spaces. The stabilizers have compact image under \(p\), so the coefficient
fixed spaces have a common basis for every unramified parameter. The fixed-level action
samples express the test action as finitely many translations. Write each translated
representative as \(x y k\) with \(x\in P\), \(y\) in the transversal, and \(k\) in the
level subgroup. Covariance supplies the character factor \(\psi(p(x))\). The other factors
are the sample weight, the fixed value \(\chi(xyk)\), and a coordinate of the vector
obtained by applying \(B\Xi(p(x))\). Summing those coordinates along the diagonal proves
the expansion.

This adapts the fixed-space calculation in `TwistedCharacter.InducedRegularity`, which
formalizes the regularity argument of Rogawski (1988), Lemma 11.1(a), and
Henniart–Lemaire (2011), II.5.7.
