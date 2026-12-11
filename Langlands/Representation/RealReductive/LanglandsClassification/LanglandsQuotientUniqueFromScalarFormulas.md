# The largest proper kernel from the scalar formulas

`LanglandsQuotientUniqueFromScalarFormulasStatement` gives
`LanglandsQuotientUniqueStatement` for a linear real reductive group of inner
type from the open-chamber scalar opposite integral and its normalized
coefficient limit. The result uses the same Haar measure in both formulas.

The inducing representation is unitary because the zero group of the zero Levi
is the whole zero Levi. `ParabolicPair.isAdmissible_normalizedInduction_of_isIrreducible`
then gives admissibility at the given complex parameter by compact Frobenius
reciprocity. This is the admissibility argument in Knapp, *Representation
Theory of Semisimple Groups* (1986), Proposition 8.4 and Remark (1), printed
pp. 207–208.

The two formulas give a nonzero intertwiner \(j\) and smooth representatives
for it. For a proper stable submodule \(U\), the Hilbert closure of \(U\) is
proper and group invariant by the Harish-Chandra closure lemmas. Its orthogonal
complement is stable under the maximal compact group and contains a nonzero
Harish-Chandra vector \(y\).

If \(x\) in \(U\) has \(j(x)\ne 0\), a compact translate of its smooth opposite
section is nonzero at the identity. Pair the corresponding translate of \(x\)
with each compact translate of \(y\). Orthogonality makes the normalized ray
coefficient zero. The ray limit and scalar integral identify that zero with
the pairing of the ordinary section evaluated at the identity and the zero
Levi orbit of the nonzero opposite value. Irreducibility of the inducing
representation forces every such ordinary evaluation to vanish. Compact
restriction determines the section, so \(y=0\), a contradiction. Thus every
proper submodule lies in \(\ker j\).

`QuotientByLargestProperSubmodule` gives the irreducible quotient and
identifies every other Langlands quotient with it. The cyclicity argument is
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups*, second edition (2000), IV.4.5–4.6, printed p. 85. The
scalar integral and coefficient limit are the inputs from IV.4.4, printed p. 84.
