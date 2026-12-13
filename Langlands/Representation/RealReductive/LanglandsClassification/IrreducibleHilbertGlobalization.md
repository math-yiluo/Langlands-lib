# Hilbert globalization from the algebraic subquotient theorem

`exists_hilbertGlobalization_of_algebraicSubquotient` assumes
`AlgebraicSubquotientTheoremStatement`. For a real reductive group of inner
type with a chosen minimal parabolic pair, it realizes any irreducible
$(\mathfrak g_{\mathbb C},K)$-module $X$ as the Harish-Chandra module of an
admissible Hilbert representation whose restriction to $K$ is unitary.
The Hilbert space lies in universe `max v w₀`, where `v` is the group
universe and `w₀` is the inducing space universe.

The algebraic input comes from Wallach, *Real Reductive Groups I* (1988),
Theorem 3.5.6, pp. 88–91, and the extension to inner type in §3.9,
especially 3.9.4 and 3.9.7–3.9.9, pp. 100–103. The lemma is a consequence
of this input and the Hilbert subquotient construction. Apply the assumed
theorem to express $X$ as a quotient of a submodule of the Harish-Chandra
module of a normalized minimal principal series. Its inducing representation
is irreducible and unitary, so
`isAdmissible_normalizedInduction_of_isIrreducible` gives admissibility.
`normalizedInductionCompactUnitary` gives unitarity on $K$ for the given
induction exponent. Passing the embedding and quotient maps to
`subquotientGlobalization` gives the required Hilbert representation and
the equivalence of modules.
